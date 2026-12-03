import './patch-baileys.js';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { execFile } from 'child_process';
import express from 'express';
import multer from 'multer';
import pino from 'pino';
import makeWASocket, {
  useMultiFileAuthState,
  DisconnectReason,
  fetchLatestBaileysVersion,
  makeCacheableSignalKeyStore,
} from '@whiskeysockets/baileys';

const createSocket = makeWASocket.default || makeWASocket;
const logger = pino({ level: 'silent' });

const PORT = process.env.PORT || 3000;
const DATA = process.env.DATA_DIR || './data';
const USERS = path.join(DATA, 'users');
const TMP = path.join(DATA, 'tmp');
const MAX_MB = Number(process.env.MAX_UPLOAD_MB || 200);
const MAX_USERS = Number(process.env.MAX_USERS || 10);
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || '';
const STABLE_MS = 15000;
const PAIR_TTL_MS = 90000; // masa berlaku kode pairing di web (ubah kalau perlu)
const SW_TTL_MS = 24 * 60 * 60 * 1000; // durasi SW 24 jam

for (const d of [DATA, USERS, TMP]) fs.mkdirSync(d, { recursive: true });

// Versi lama web ini cuma punya 1 sesi WA untuk semua orang. Hapus sesi lama itu
// supaya login WhatsApp orang lain tidak tersimpan di server tanpa pemiliknya.
for (const old of ['session', 'contacts.json', 'privacy.json']) {
  try {
    if (fs.existsSync(path.join(DATA, old))) {
      fs.rmSync(path.join(DATA, old), { recursive: true, force: true });
      console.log(`[MIGRASI] Data lama "${old}" dihapus (sekarang tiap pengguna punya sesi sendiri)`);
    }
  } catch {}
}

process.on('uncaughtException', (e) => console.error('[UNCAUGHT]', e.message));
process.on('unhandledRejection', (e) => console.error('[UNHANDLED]', e?.message || e));

const digits = (j) => String(j || '').split(':')[0].split('@')[0].replace(/[^0-9]/g, '');

let waVer = null, waVerAt = 0;
async function getWaVersion() {
  if (waVer && Date.now() - waVerAt < 600000) return waVer;
  try {
    const r = await fetch('https://web.whatsapp.com/sw.js', { signal: AbortSignal.timeout(10000) });
    const m = (await r.text()).match(/"client_revision":\s*(\d{6,})/);
    if (m) waVer = [2, 3000, Number(m[1])];
  } catch {}
  if (!waVer) { try { const r = await fetchLatestBaileysVersion(); if (r?.version) waVer = r.version; } catch {} }
  waVerAt = Date.now();
  return waVer || [2, 3000, 1015901307];
}

// ================= SATU SESI = SATU PENGGUNA =================
class Sess {
  constructor(uid) {
    this.uid = uid;
    this.dir = path.join(USERS, uid);
    this.sessDir = path.join(this.dir, 'session');
    this.previewDir = path.join(this.dir, 'sw_previews');
    fs.mkdirSync(this.sessDir, { recursive: true });
    fs.mkdirSync(this.previewDir, { recursive: true });
    this.cfile = path.join(this.dir, 'contacts.json');
    this.pfile = path.join(this.dir, 'privacy.json');
    this.sfile = path.join(this.dir, 'statuses.json');
    this.list = []; this.byPn = new Map(); this.byLid = new Map(); this.hidden = new Set();
    this.statuses = [];
    this.myLid = '';
    this.lastChange = 0; this.version = 0; this.saveTimer = null;
    this.sock = null; this.status = 'idle'; this.pairing = null; this.lastError = ''; this.reconnectTimer = null;
    this.pairTimer = null;
    try { this.list = JSON.parse(fs.readFileSync(this.cfile, 'utf8')).contacts || []; this.reindex(); } catch {}
    try { this.hidden = new Set(JSON.parse(fs.readFileSync(this.pfile, 'utf8')).hidden || []); } catch {}
    try { this.statuses = JSON.parse(fs.readFileSync(this.sfile, 'utf8')).statuses || []; } catch {}
    this.cleanupStatuses();
    if (fs.existsSync(path.join(this.sessDir, 'creds.json'))) this.start().catch((e) => (this.lastError = e.message));
  }
  reindex() {
    this.byPn.clear(); this.byLid.clear();
    for (const e of this.list) { if (e.pn) this.byPn.set(e.pn, e); if (e.lid) this.byLid.set(e.lid, e); }
  }
  touch() {
    this.lastChange = Date.now(); this.version++;
    if (this.saveTimer) return;
    this.saveTimer = setTimeout(() => {
      this.saveTimer = null;
      try { fs.writeFileSync(this.cfile, JSON.stringify({ contacts: this.list })); } catch {}
    }, 2000);
  }
  savePriv() { fs.writeFileSync(this.pfile, JSON.stringify({ hidden: [...this.hidden] })); }
  saveStatuses() {
    try { fs.writeFileSync(this.sfile, JSON.stringify({ statuses: this.statuses }, null, 2)); } catch {}
  }

  cleanupStatuses() {
    const now = Date.now();
    const valid = [];
    let changed = false;
    for (const item of this.statuses) {
      if (!item || now >= item.expiresAt) {
        changed = true;
        if (item?.previewFile) {
          const p = path.join(this.previewDir, path.basename(item.previewFile));
          try { if (fs.existsSync(p)) fs.unlinkSync(p); } catch {}
        }
      } else {
        valid.push(item);
      }
    }
    if (changed) {
      this.statuses = valid;
      this.saveStatuses();
    }
    return this.statuses;
  }

  addStatusRecord(record) {
    this.cleanupStatuses();
    this.statuses.unshift(record);
    this.saveStatuses();
  }

  async deleteStatus(id, { force = false } = {}) {
    this.cleanupStatuses();
    const idx = this.statuses.findIndex((x) => x.id === id);
    if (idx === -1) throw new Error('SW tidak ditemukan atau sudah kedaluwarsa (24 jam).');
    const target = this.statuses[idx];

    // force = true -> cuma hapus dari daftar panel (tanpa menarik SW di WhatsApp)
    if (!force) {
      if (this.status !== 'open' || !this.sock) throw new Error('WhatsApp belum terhubung.');
      await this.resolveSelfLid();

      const selfJid = `${digits(this.sock.user?.id)}@s.whatsapp.net`;
      // Key asli SW yang kita kirim (outgoing -> fromMe: true)
      const key = { remoteJid: 'status@broadcast', fromMe: true, id: target.id };

      const allJids = [...new Set([...this.selfJids(), ...(target.statusJidList || [])])];
      const pnOnly = allJids.filter((j) => j.endsWith('@s.whatsapp.net'));

      // Pakai sendMessage({ delete }) supaya Baileys otomatis memasang atribut edit="7"
      // (tanpa atribut ini WhatsApp mengabaikan / menolak REVOKE untuk status@broadcast).
      const attempts = [{ key, jids: allJids }];
      if (pnOnly.length && pnOnly.length !== allJids.length) attempts.push({ key, jids: pnOnly });
      attempts.push({ key: { ...key, participant: selfJid }, jids: pnOnly.length ? pnOnly : allJids });

      let lastErr = null, ok = false;
      for (const a of attempts) {
        try {
          await this.sock.sendMessage('status@broadcast', { delete: a.key }, { statusJidList: a.jids, broadcast: true });
          ok = true; break;
        } catch (e) {
          lastErr = e;
          console.error('[DELETE SW] percobaan gagal:', e?.message || e);
        }
      }
      if (!ok) throw new Error('Gagal menarik SW dari WhatsApp: ' + (lastErr?.message || 'tidak diketahui'));
    }

    if (target.previewFile) {
      const p = path.join(this.previewDir, path.basename(target.previewFile));
      try { if (fs.existsSync(p)) fs.unlinkSync(p); } catch {}
    }
    const i2 = this.statuses.findIndex((x) => x.id === id);
    if (i2 !== -1) this.statuses.splice(i2, 1);
    this.saveStatuses();
  }

  upsert(c) {
    let pn = '', lid = '';
    for (const j of [c.id, c.lid, c.phoneNumber, c.jid].filter(Boolean).map(String)) {
      if (j.endsWith('@lid')) lid = digits(j);
      else if (j.endsWith('@s.whatsapp.net')) pn = digits(j);
    }
    if (!pn && !lid) return;
    const myPn = digits(this.sock?.user?.id);
    if (myPn && pn === myPn && lid) this.myLid = lid;

    const name = c.name || '';
    const a = pn && this.byPn.get(pn);
    const b = lid && this.byLid.get(lid);
    let e = a || b;
    if (a && b && a !== b) {
      a.name = a.name || b.name; a.lid = a.lid || b.lid;
      this.list = this.list.filter((x) => x !== b);
      if (this.hidden.has(b.id)) this.hidden.add(a.id);
      this.reindex(); e = a;
    }
    if (!e) {
      if (!name) return; // hanya kontak tersimpan (punya nama address book)
      e = { id: crypto.randomBytes(4).toString('hex'), name, pn: '', lid: '' };
      this.list.push(e);
    }
    let changed = !a && !b;
    if (name && e.name !== name) { e.name = name; changed = true; }
    if (pn && !e.pn) { e.pn = pn; this.byPn.set(pn, e); changed = true; }
    if (lid && !e.lid) { e.lid = lid; this.byLid.set(lid, e); changed = true; }
    if (changed) this.touch();
  }

  async resolveSelfLid() {
    try {
      const u = this.sock?.user || {};
      const credsMe = this.sock?.authState?.creds?.me || {};
      const myPn = digits(u.id || credsMe.id);
      const directLid = digits(u.lid || credsMe.lid || this.myLid || (myPn && this.byPn.get(myPn)?.lid));
      if (directLid) {
        this.myLid = directLid;
        return directLid;
      }
      if (myPn && this.sock?.onWhatsApp) {
        const res = await this.sock.onWhatsApp(`${myPn}@s.whatsapp.net`);
        const foundLid = digits(res?.[0]?.lid);
        if (foundLid) {
          this.myLid = foundLid;
          return foundLid;
        }
      }
    } catch {}
    return '';
  }

  selfJids() {
    const u = this.sock?.user || {};
    const credsMe = this.sock?.authState?.creds?.me || {};
    const out = new Set();
    const myPn = digits(u.id || credsMe.id);
    const myLid = digits(u.lid || credsMe.lid || this.myLid || (myPn && this.byPn.get(myPn)?.lid));
    // Masukkan PN dan LID pengirim sendiri agar SW selalu muncul di HP pengirim
    if (myPn) out.add(`${myPn}@s.whatsapp.net`);
    if (myLid) out.add(`${myLid}@lid`);
    return [...out];
  }

  // Satu JID per kontak: nomor (PN) diutamakan, LID dipakai hanya kalau kontak tidak punya nomor.
  // Sebelumnya tiap kontak dikirim DUA kali (PN + LID) -> 620 "penerima" untuk ~310 kontak, perangkat
  // yang sama dienkripsi dobel dan server WhatsApp bisa diam-diam membuang SW-nya.
  viewerJids({ pnOnly = false } = {}) {
    const s = new Set();
    const myPn = digits(this.sock?.user?.id || this.sock?.authState?.creds?.me?.id);
    if (myPn) s.add(`${myPn}@s.whatsapp.net`); // pengirim sendiri selalu ikut supaya SW terlihat di HP sendiri
    else for (const j of this.selfJids()) if (j.endsWith('@s.whatsapp.net') || !pnOnly) s.add(j);
    for (const e of this.list) {
      if (this.hidden.has(e.id)) continue;
      if (e.pn) s.add(`${e.pn}@s.whatsapp.net`);
      else if (e.lid && !pnOnly) s.add(`${e.lid}@lid`);
    }
    return [...s];
  }

  readiness() {
    const total = this.list.length;
    const idleMs = Date.now() - this.lastChange;
    return { total, ready: this.status === 'open' && total > 0 && idleMs > STABLE_MS, secondsToStable: Math.max(0, Math.ceil((STABLE_MS - idleMs) / 1000)) };
  }

  async start() {
    this.reconnectTimer = null;
    try { this.sock?.ev?.removeAllListeners(); this.sock?.end?.(); } catch {}
    const { state, saveCreds } = await useMultiFileAuthState(this.sessDir);
    const s = createSocket({
      version: await getWaVersion(),
      logger,
      auth: { creds: state.creds, keys: makeCacheableSignalKeyStore(state.keys, logger) },
      browser: ['Ubuntu', 'Chrome', '20.0.04'],
      printQRInTerminal: false,
      syncFullHistory: false,
      markOnlineOnConnect: false,
      defaultQueryTimeoutMs: 60000,
    });
    this.sock = s; this.status = 'connecting';

    s.ev.on('creds.update', (upd) => {
      if (upd?.me?.lid) this.myLid = digits(upd.me.lid);
      saveCreds(upd);
    });
    s.ev.on('contacts.upsert', (cs) => cs.forEach((c) => this.upsert(c)));
    s.ev.on('contacts.update', (cs) => cs.forEach((c) => this.upsert(c)));
    s.ev.on('messaging-history.set', ({ contacts }) => (contacts || []).forEach((c) => this.upsert(c)));
    s.ev.on('lid-mapping.update', (m) => {
      const lid = m?.lid, pn = m?.pn || m?.phoneNumber;
      if (lid && pn) this.upsert({ id: String(pn).includes('@') ? pn : `${pn}@s.whatsapp.net`, lid: String(lid).includes('@') ? lid : `${lid}@lid` });
    });
    s.ev.on('connection.update', ({ connection, lastDisconnect }) => {
      if (s !== this.sock) return;
      if (connection === 'open') {
        this.status = 'open'; this.pairing = null; this.lastError = ''; this.lastChange = Date.now();
        clearTimeout(this.pairTimer); this.pairTimer = null;
        this.resolveSelfLid().catch(() => {});
        setTimeout(() => this.resync().catch(() => {}), 8000);
      } else if (connection === 'close') {
        const code = lastDisconnect?.error?.output?.statusCode;
        this.status = 'idle';
        if (code === DisconnectReason.loggedOut) {
          this.wipe(); return;
        }
        const registered = Boolean(s.authState.creds.registered);
        if (registered || code === DisconnectReason.restartRequired) {
          this.status = 'connecting';
          this.reconnectTimer = setTimeout(() => this.start().catch((e) => (this.lastError = e.message)), code === 405 ? 30000 : 3000);
        } else if (this.pairing) {
          clearTimeout(this.pairTimer); this.pairTimer = null;
          this.lastError = 'Kode pairing kedaluwarsa, buat ulang.'; this.pairing = null;
        }
      }
    });
    return s;
  }
  wipe() {
    clearTimeout(this.pairTimer); this.pairTimer = null;
    clearTimeout(this.reconnectTimer);
    try { this.sock?.ev?.removeAllListeners(); this.sock?.end?.(); } catch {}
    fs.rmSync(this.sessDir, { recursive: true, force: true }); fs.mkdirSync(this.sessDir, { recursive: true });
    fs.rmSync(this.previewDir, { recursive: true, force: true }); fs.mkdirSync(this.previewDir, { recursive: true });
    this.sock = null; this.status = 'idle'; this.pairing = null; this.myLid = '';
    this.list = []; this.reindex(); this.hidden.clear(); this.statuses = [];
    try { fs.rmSync(this.cfile, { force: true }); fs.rmSync(this.pfile, { force: true }); fs.rmSync(this.sfile, { force: true }); } catch {}
    this.version++;
  }
  // Batalkan proses pairing yang lagi jalan (tombol "Batal" / kode basi)
  cancelPair() {
    clearTimeout(this.pairTimer); this.pairTimer = null;
    if (this.status === 'open') return;
    if (this.sock?.authState?.creds?.registered) { this.pairing = null; this.lastError = ''; return; }
    this.wipe();
    this.lastError = '';
  }
  async resync() {
    if (this.status !== 'open') return false;
    try {
      await this.sock.resyncAppState(['critical_block', 'critical_unblock_low', 'regular_high', 'regular_low', 'regular'], true);
      return true;
    } catch (e) { this.lastError = 'Resync gagal: ' + (e?.message || e); return false; }
  }
  async requestPair(numberRaw, customRaw) {
    let number = digits(numberRaw);
    if (number.startsWith('0')) number = '62' + number.slice(1);
    if (number.length < 9 || number.length > 15) throw new Error('Nomor tidak valid (pakai format 628xxx)');
    const custom = String(customRaw || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
    if (custom && custom.length !== 8) throw new Error('Kode custom harus tepat 8 huruf/angka');
    if (this.status === 'open') throw new Error('WhatsApp sudah terhubung');
    clearTimeout(this.reconnectTimer);
    clearTimeout(this.pairTimer); this.pairTimer = null;
    this.lastError = '';
    const s = await this.start();
    await new Promise((r) => setTimeout(r, 3500));
    let code, usedCustom = Boolean(custom);
    try {
      try { code = await s.requestPairingCode(number, custom || undefined); }
      catch (e) {
        if (!custom) throw e;
        usedCustom = false;
        code = await s.requestPairingCode(number);
      }
    } catch (e) {
      this.cancelPair(); // bersihkan socket yang nyangkut kalau gagal minta kode
      throw e;
    }
    code = String(code).match(/.{1,4}/g)?.join('-') || code;
    this.pairing = { code, number, usedCustom, expiresAt: Date.now() + PAIR_TTL_MS };
    this.pairTimer = setTimeout(() => {
      this.pairTimer = null;
      if (this.pairing && this.status !== 'open' && !this.sock?.authState?.creds?.registered) {
        this.cancelPair();
        this.lastError = 'Kode pairing kedaluwarsa, buat ulang.';
      }
    }, PAIR_TTL_MS);
    return this.pairing;
  }
}

const sessions = new Map();
const getSess = (uid) => {
  let s = sessions.get(uid);
  if (!s) { s = new Sess(uid); sessions.set(uid, s); }
  return s;
};

// Pembersihan otomatis SW kedaluwarsa (> 24 jam) tiap 1 menit
setInterval(() => {
  for (const s of sessions.values()) s.cleanupStatuses();
}, 60 * 1000);

// ================= WEB =================
const app = express();
app.set('trust proxy', 1);
app.use(express.json());
app.use(express.static('public'));

const token = () => crypto.createHmac('sha256', ADMIN_PASSWORD || 'none').update('vinz-kazuma-swhd').digest('hex');
const cookieOf = (req, k) => (req.headers.cookie || '').split(';').map((x) => x.trim().split('=')).find(([n]) => n === k)?.[1];
const safeEq = (a, b) => a && b && a.length === b.length && crypto.timingSafeEqual(Buffer.from(a), Buffer.from(b));
const secureFlag = (req) => (req.headers['x-forwarded-proto'] === 'https' ? '; Secure' : '');
const setCookie = (res, req, name, val, age) => {
  const prev = res.getHeader('Set-Cookie') || [];
  res.setHeader('Set-Cookie', [].concat(prev, `${name}=${val}; HttpOnly; SameSite=Strict; Path=/; Max-Age=${age}${secureFlag(req)}`));
};

const auth = (req, res, next) => {
  if (!ADMIN_PASSWORD) return res.status(500).json({ error: 'ADMIN_PASSWORD belum di-set di Railway Variables' });
  if (!safeEq(cookieOf(req, 'vk'), token())) return res.status(401).json({ error: 'Belum login' });
  let uid = cookieOf(req, 'vk_uid');
  if (!/^[a-f0-9]{24}$/.test(uid || '')) {
    if (fs.readdirSync(USERS).length >= MAX_USERS) return res.status(503).json({ error: 'Server penuh, coba lagi nanti' });
    uid = crypto.randomBytes(12).toString('hex');
    setCookie(res, req, 'vk_uid', uid, 31536000);
  } else if (!fs.existsSync(path.join(USERS, uid)) && fs.readdirSync(USERS).length >= MAX_USERS) {
    return res.status(503).json({ error: 'Server penuh, coba lagi nanti' });
  }
  req.S = getSess(uid);
  next();
};

const tries = new Map();
app.post('/api/login', (req, res) => {
  const t = tries.get(req.ip) || { n: 0, at: Date.now() };
  if (Date.now() - t.at > 600000) { t.n = 0; t.at = Date.now(); }
  if (t.n >= 8) return res.status(429).json({ error: 'Terlalu banyak percobaan, tunggu 10 menit' });
  const h = (x) => crypto.createHash('sha256').update(String(x)).digest('hex');
  const ok = ADMIN_PASSWORD && safeEq(h(req.body.password || ''), h(ADMIN_PASSWORD));
  if (!ok) { t.n++; tries.set(req.ip, t); return res.status(401).json({ error: ADMIN_PASSWORD ? 'Password salah' : 'ADMIN_PASSWORD belum di-set' }); }
  setCookie(res, req, 'vk', token(), 2592000);
  res.json({ ok: true });
});

app.get('/api/state', auth, (req, res) => {
  const S = req.S, r = S.readiness();
  res.json({
    owner: 'Vinz Kazuma', status: S.status,
    pairing: S.pairing && { ...S.pairing, secondsLeft: Math.max(0, Math.ceil((S.pairing.expiresAt - Date.now()) / 1000)) },
    error: S.lastError,
    me: S.sock?.user ? digits(S.sock.user.id) : null,
    contacts: { total: r.total, withLid: S.list.filter((e) => e.lid).length, hidden: S.hidden.size, ready: r.ready, secondsToStable: r.secondsToStable, version: S.version },
    maxMb: MAX_MB,
  });
});
app.get('/api/contacts', auth, (req, res) =>
  res.json(req.S.list.map((e) => ({ id: e.id, name: e.name, pn: e.pn, hidden: req.S.hidden.has(e.id) })).sort((a, b) => a.name.localeCompare(b.name))));

app.post('/api/pair', auth, async (req, res) => {
  try { res.json(await req.S.requestPair(req.body.number, req.body.code)); }
  catch (e) { req.S.lastError = e.message; res.status(400).json({ error: e.message }); }
});
app.post('/api/cancel-pair', auth, (req, res) => { req.S.cancelPair(); res.json({ ok: true }); });
app.post('/api/resync', auth, async (req, res) => res.json({ ok: await req.S.resync() }));
app.post('/api/logout-wa', auth, async (req, res) => {
  try { await req.S.sock?.logout(); } catch {}
  req.S.wipe(); res.json({ ok: true });
});

app.post('/api/privacy', auth, (req, res) => {
  const { ids, hide } = req.body;
  if (!Array.isArray(ids)) return res.status(400).json({ error: 'ids harus array' });
  const valid = new Set(req.S.list.map((e) => e.id));
  for (const id of ids) if (valid.has(id)) (hide ? req.S.hidden.add(id) : req.S.hidden.delete(id));
  req.S.savePriv(); res.json({ hidden: req.S.hidden.size });
});
app.post('/api/privacy/clear', auth, (req, res) => { req.S.hidden.clear(); req.S.savePriv(); res.json({ hidden: 0 }); });

// ================= SW AKTIF & HAPUS SW =================
app.get('/api/statuses', auth, (req, res) => {
  const active = req.S.cleanupStatuses();
  res.json(active.map(({ statusJidList, participant, previewFile, ...safe }) => safe));
});

app.get('/api/sw-preview/:id', auth, (req, res) => {
  const active = req.S.cleanupStatuses();
  const target = active.find((x) => x.id === req.params.id);
  if (!target?.previewFile) return res.status(404).end();
  const fullPath = path.join(req.S.previewDir, path.basename(target.previewFile));
  if (!fs.existsSync(fullPath)) return res.status(404).end();
  res.sendFile(path.resolve(fullPath));
});

app.post('/api/statuses/:id/delete', auth, async (req, res) => {
  try {
    await req.S.deleteStatus(req.params.id, { force: req.body?.force === true });
    res.json({ ok: true });
  } catch (e) {
    res.status(400).json({ error: e.message });
  }
});

// ================= NORMALISASI VIDEO (biar bisa diputar di WhatsApp) =================
// WhatsApp cuma bisa memutar MP4 dengan video H.264 (yuv420p) + audio AAC.
// Video dari iPhone (HEVC), .mov, .webm, atau 10-bit/HDR sering "tidak dapat memuat video ini".
// - Kalau sudah H.264 yuv420p (+AAC/tanpa audio): cuma di-remux (tanpa re-encode, kualitas tetap 100%).
// - Kalau tidak: di-convert ke H.264 CRF 17 (hampir tanpa kehilangan kualitas).
let FFMPEG = 'ffmpeg';
try { const m = await import('ffmpeg-static'); if (m.default) FFMPEG = m.default; } catch {}

const runFfmpeg = (args, timeout = 10 * 60 * 1000) => new Promise((resolve, reject) => {
  execFile(FFMPEG, args, { timeout, maxBuffer: 20 * 1024 * 1024 }, (err, stdout, stderr) => {
    if (err && !String(stderr || '').includes('Stream #')) return reject(new Error('ffmpeg gagal: ' + (err.message || err)));
    resolve(String(stderr || ''));
  });
});

async function normalizeVideo(input) {
  const out = `${input}.wa.mp4`;
  let info = '';
  try { info = await runFfmpeg(['-hide_banner', '-i', input]); } catch (e) { info = ''; }
  const vLine = (info.match(/Stream #.*Video:.*/) || [''])[0];
  const aLine = (info.match(/Stream #.*Audio:.*/) || [''])[0];
  const videoOk = /Video:\s*h264/i.test(vLine) && /yuv420p(?!\d)/i.test(vLine) && !/10le|10be/i.test(vLine);
  const audioOk = !aLine || /Audio:\s*aac/i.test(aLine);
  const base = ['-hide_banner', '-y', '-i', input, '-map', '0:v:0', '-map', '0:a:0?', '-sn', '-dn', '-map_metadata', '-1'];
  try {
    if (videoOk) {
      await runFfmpeg([...base, '-c:v', 'copy', ...(audioOk ? ['-c:a', 'copy'] : ['-c:a', 'aac', '-b:a', '160k']), '-movflags', '+faststart', out]);
    } else {
      await runFfmpeg([...base, '-c:v', 'libx264', '-preset', 'veryfast', '-crf', '17', '-pix_fmt', 'yuv420p',
        '-vf', 'scale=trunc(iw/2)*2:trunc(ih/2)*2', '-c:a', 'aac', '-b:a', '160k', '-movflags', '+faststart', out]);
    }
    if (!fs.existsSync(out) || fs.statSync(out).size < 1024) throw new Error('hasil convert kosong');
    return { path: out, converted: !videoOk };
  } catch (e) {
    try { fs.unlinkSync(out); } catch {}
    console.error('[VIDEO] normalisasi gagal, pakai file asli:', e.message);
    return { path: input, converted: false };
  }
}

const upload = multer({ dest: TMP, limits: { fileSize: MAX_MB * 1024 * 1024 } });
async function resolveDest(sock, target) {
  let n = digits(target);
  if (n.startsWith('0')) n = '62' + n.slice(1);
  if (n.length < 9 || n.length > 15) throw new Error('Nomor tujuan tidak valid');
  const r = await sock.onWhatsApp(`${n}@s.whatsapp.net`);
  if (!r?.[0]?.exists) throw new Error('Nomor tujuan tidak terdaftar di WhatsApp');
  return r[0].jid || `${n}@s.whatsapp.net`;
}

// ================= PENGIRIMAN TAHAN ERROR "No sessions" =================
// "No sessions" = ada perangkat penerima yang sesi enkripsinya belum ada di bot (libsignal).
// Penanganan: (1) retry dengan daftar penerima lebih kecil, (2) "pemanasan" sesi per batch kecil
// lalu kirim ulang, (3) kirim ke chat sendiri tidak lagi menggagalkan upload SW.
const isSessionErr = (e) => /no sessions?|session/i.test(String(e?.message || e));
const chunk = (arr, n) => { const o = []; for (let i = 0; i < arr.length; i += n) o.push(arr.slice(i, i + n)); return o; };
const stageErr = (label, e) => { const x = new Error(`[${label}] ${e?.message || e}`); x.cause = e; return x; };

// Cek sesi enkripsi tiap kontak dalam batch kecil SEBELUM kirim SW.
// Kontak yang sesinya tidak bisa dibuat (akun hilang/prekey bermasalah) dibuang dari daftar penerima,
// supaya satu kontak bermasalah tidak menggagalkan seluruh SW ("No sessions" / "Timed Out").
// Best-effort: kalau API tidak tersedia atau error, daftar asli dipakai apa adanya.
async function filterSendable(sock, jids) {
  try {
    const repo = sock.signalRepository;
    if (!repo?.jidToSignalProtocolAddress || typeof sock.getUSyncDevices !== 'function' || typeof sock.assertSessions !== 'function') {
      return { jids, dropped: 0, checked: false };
    }
    const userKey = (j) => String(j).split('@')[0].split(':')[0];
    const bad = new Set();
    for (const server of ['s.whatsapp.net', 'lid']) {
      const group = jids.filter((j) => j.endsWith('@' + server));
      for (const part of chunk(group, 40)) {
        try {
          const devs = await sock.getUSyncDevices(part, false, false);
          const devJids = (devs || []).map((d) => d.jid || `${d.user}${d.device ? ':' + d.device : ''}@${server}`);
          if (!devJids.length) continue;
          await sock.assertSessions(devJids, false);
          const addrs = devJids.map((j) => String(repo.jidToSignalProtocolAddress(j)));
          const have = await sock.authState.keys.get('session', addrs);
          devJids.forEach((dj, i) => { if (!have?.[addrs[i]]) bad.add(userKey(dj)); });
        } catch (e) { console.error('[CEK SESI] batch dilewati:', e?.message || e); }
      }
    }
    const out = jids.filter((j) => !bad.has(userKey(j)));
    if (!out.length) return { jids, dropped: 0, checked: false };
    console.log(`[CEK SESI] ${out.length}/${jids.length} penerima siap, ${jids.length - out.length} dilewati`);
    return { jids: out, dropped: jids.length - out.length, checked: true };
  } catch (e) {
    console.error('[CEK SESI] gagal, pakai daftar asli:', e?.message || e);
    return { jids, dropped: 0, checked: false };
  }
}

async function sendDirect(sock, dest, content) {
  try { return await sock.sendMessage(dest, content); }
  catch (e) {
    if (!isSessionErr(e)) throw e;
    console.error('[KIRIM] No sessions, refresh sesi lalu coba lagi:', e?.message || e);
    try { await sock.assertSessions?.([dest], true); } catch {}
    return await sock.sendMessage(dest, content);
  }
}

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

async function sendStatusResilient(S, content) {
  await S.resolveSelfLid();
  const pnRaw = S.viewerJids({ pnOnly: true });
  const mixedRaw = S.viewerJids();

  // Percobaan 1: hanya nomor (PN) yang sudah dibersihkan dari kontak bermasalah.
  // Percobaan 2 (hanya kalau ada kontak yang cuma punya LID): ditambah LID.
  const pn = await filterSendable(S.sock, pnRaw);
  const tries = [pn.jids];
  if (mixedRaw.length !== pnRaw.length) tries.push(mixedRaw);

  // Pantau balasan server WhatsApp: Baileys TIDAK melempar error kalau SW diam-diam tidak tayang.
  // - ack    = server WhatsApp menerima SW
  // - receipt = ada perangkat penonton (termasuk HP sendiri) yang benar-benar menerima SW
  const acks = new Map();
  const receipts = new Map(); // id -> jumlah penerima unik
  const onAck = (node) => { try { if (node?.attrs?.id) acks.set(node.attrs.id, node.attrs); } catch {} };
  const onReceipt = (list) => {
    try {
      for (const u of list || []) {
        const id = u?.key?.id; if (!id) continue;
        const who = u?.receipt?.userJid || u?.key?.participant || u?.key?.remoteJid || 'x';
        if (!receipts.has(id)) receipts.set(id, new Set());
        receipts.get(id).add(String(who));
      }
    } catch {}
  };
  const onMsgUpdate = (list) => {
    try {
      for (const u of list || []) {
        const id = u?.key?.id; if (!id || u?.key?.remoteJid !== 'status@broadcast') continue;
        if (u?.update?.status && Number(u.update.status) >= 3) { // 3 = DELIVERY_ACK
          if (!receipts.has(id)) receipts.set(id, new Set());
          receipts.get(id).add('server');
        }
      }
    } catch {}
  };
  S.sock.ws?.on?.('CB:ack,class:message', onAck);
  S.sock.ev?.on?.('message-receipt.update', onReceipt);
  S.sock.ev?.on?.('messages.update', onMsgUpdate);

  const errs = [];
  try {
    for (const jids of tries) {
      if (S.status !== 'open') break;
      try {
        // Reset memori sender-key status supaya kunci SW dibagikan ulang ke semua penonton.
        try { await S.sock.authState.keys.set({ 'sender-key-memory': { 'status@broadcast': null } }); } catch {}

        const sent = await S.sock.sendMessage('status@broadcast', content, { broadcast: true, statusJidList: jids });
        const id = sent?.key?.id;
        // Tunggu sampai 25 detik (SW video + ratusan penerima butuh waktu)
        for (let i = 0; i < 83 && id && !acks.has(id) && !receipts.has(id); i++) await sleep(300);
        const ack = id ? acks.get(id) : null;
        const delivered = id ? (receipts.get(id)?.size || 0) : 0;
        console.log(`[SW] terkirim id=${id} penerima=${jids.length} ack=${ack ? JSON.stringify(ack) : 'belum ada'} diterima=${delivered}`);
        if (ack?.error) throw new Error(`Ditolak server WhatsApp (kode ${ack.error})`);
        if (!ack && !delivered) console.error('[SW] PERINGATAN: server WhatsApp tidak membalas, SW kemungkinan tidak tayang.');
        return { sent, jids, skipped: pn.dropped, acked: !!ack || delivered > 0, delivered };
      } catch (e) {
        errs.push(e);
        console.error(`[SW] gagal (penerima=${jids.length}):`, e?.stack || e?.message || e);
      }
    }
  } finally {
    try { S.sock.ws?.off?.('CB:ack,class:message', onAck); } catch {}
    try { S.sock.ev?.off?.('message-receipt.update', onReceipt); } catch {}
    try { S.sock.ev?.off?.('messages.update', onMsgUpdate); } catch {}
  }
  // Tampilkan error PERTAMA (penyebab asli), bukan error percobaan terakhir
  throw errs[0] || new Error('WhatsApp tidak terhubung');
}

app.post('/api/upload', auth, (req, res) => {
  upload.single('file')(req, res, async (err) => {
    const f = req.file, S = req.S;
    let sendPath = null;
    const done = () => { if (f) fs.unlink(f.path, () => {}); if (sendPath && sendPath !== f?.path) fs.unlink(sendPath, () => {}); };
    try {
      if (err) throw new Error(err.code === 'LIMIT_FILE_SIZE' ? `File melebihi ${MAX_MB} MB` : err.message);
      if (!f) throw new Error('File belum dipilih');
      if (S.status !== 'open') throw new Error('WhatsApp belum terhubung');
      if (!S.readiness().ready) throw new Error('Kontak belum selesai terdeteksi');
      const isVideo = f.mimetype.startsWith('video/');
      if (!isVideo && !f.mimetype.startsWith('image/')) throw new Error('Hanya video/foto');
      const { mode, target } = req.body;
      const caption = String(req.body.caption || '').slice(0, 700) || undefined;
      sendPath = f.path;
      if (isVideo) sendPath = (await normalizeVideo(f.path)).path;
      const content = isVideo
        ? { video: { url: sendPath }, mimetype: 'video/mp4', caption }
        : { image: { url: sendPath }, mimetype: f.mimetype, caption };
      const selfJid = `${digits(S.sock.user.id)}@s.whatsapp.net`;

      let dest;
      if (mode === 'send') dest = target && target !== 'self' ? await resolveDest(S.sock, target) : selfJid;
      else if (mode === 'send_status') dest = selfJid;
      else throw new Error('Mode tidak valid');

      if (mode === 'send') {
        try { await sendDirect(S.sock, dest, content); } catch (e) { throw stageErr('kirim ke chat', e); }
      } else {
        // Mode SW: salinan ke chat sendiri hanya bonus, kalau gagal tidak boleh menggagalkan SW
        try { await sendDirect(S.sock, dest, content); }
        catch (e) { console.error('[UPLOAD] salinan ke chat sendiri gagal (dilewati):', e?.message || e); }
      }
      const out = { ok: true, sentTo: dest.split('@')[0] };

      if (mode === 'send_status') {
        let jids, sentSw;
        let skipped = 0, acked = false, delivered = 0;
        try { ({ sent: sentSw, jids, skipped, acked, delivered } = await sendStatusResilient(S, content)); }
        catch (e) { throw stageErr('kirim SW', e); }

        if (sentSw?.key?.id) {
          const ext = isVideo ? '.mp4' : (path.extname(f.originalname || '') || '.jpg');
          const previewFile = `${sentSw.key.id}${ext}`;
          try {
            fs.copyFileSync(sendPath, path.join(S.previewDir, previewFile));
          } catch {}

          const now = Date.now();
          S.addStatusRecord({
            id: sentSw.key.id,
            participant: sentSw.key.participant || selfJid,
            statusJidList: jids,
            mediaType: isVideo ? 'video' : 'image',
            caption: caption || '',
            previewFile,
            viewers: jids.length,
            hidden: S.hidden.size,
            createdAt: now,
            expiresAt: now + SW_TTL_MS,
          });
        }

        out.status = { viewers: jids.length, hidden: S.hidden.size, skipped, acked, delivered };
      }
      res.json(out);
    } catch (e) {
      res.status(400).json({ error: e.message });
    } finally { done(); }
  });
});

app.listen(PORT, () => console.log(`SW HD by Vinz Kazuma jalan di port ${PORT}`));

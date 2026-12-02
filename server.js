import './patch-baileys.js';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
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

  viewerJids({ pnOnly = false } = {}) {
    const s = new Set();
    // Prioritaskan JID/LID pengirim sendiri di urutan paling awal (termasuk saat fallback pnOnly)
    for (const j of this.selfJids()) s.add(j);
    for (const e of this.list) {
      if (this.hidden.has(e.id)) continue;
      if (e.pn) s.add(`${e.pn}@s.whatsapp.net`);
      if (e.lid && !pnOnly) s.add(`${e.lid}@lid`);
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

const upload = multer({ dest: TMP, limits: { fileSize: MAX_MB * 1024 * 1024 } });
async function resolveDest(sock, target) {
  let n = digits(target);
  if (n.startsWith('0')) n = '62' + n.slice(1);
  if (n.length < 9 || n.length > 15) throw new Error('Nomor tujuan tidak valid');
  const r = await sock.onWhatsApp(`${n}@s.whatsapp.net`);
  if (!r?.[0]?.exists) throw new Error('Nomor tujuan tidak terdaftar di WhatsApp');
  return r[0].jid || `${n}@s.whatsapp.net`;
}

app.post('/api/upload', auth, (req, res) => {
  upload.single('file')(req, res, async (err) => {
    const f = req.file, S = req.S;
    const done = () => f && fs.unlink(f.path, () => {});
    try {
      if (err) throw new Error(err.code === 'LIMIT_FILE_SIZE' ? `File melebihi ${MAX_MB} MB` : err.message);
      if (!f) throw new Error('File belum dipilih');
      if (S.status !== 'open') throw new Error('WhatsApp belum terhubung');
      if (!S.readiness().ready) throw new Error('Kontak belum selesai terdeteksi');
      const isVideo = f.mimetype.startsWith('video/');
      if (!isVideo && !f.mimetype.startsWith('image/')) throw new Error('Hanya video/foto');
      const { mode, target } = req.body;
      const caption = String(req.body.caption || '').slice(0, 700) || undefined;
      const content = isVideo
        ? { video: { url: f.path }, mimetype: 'video/mp4', caption }
        : { image: { url: f.path }, mimetype: f.mimetype, caption };
      const selfJid = `${digits(S.sock.user.id)}@s.whatsapp.net`;

      let dest;
      if (mode === 'send') dest = target && target !== 'self' ? await resolveDest(S.sock, target) : selfJid;
      else if (mode === 'send_status') dest = selfJid;
      else throw new Error('Mode tidak valid');

      await S.sock.sendMessage(dest, content);
      const out = { ok: true, sentTo: dest.split('@')[0] };

      if (mode === 'send_status') {
        await S.resolveSelfLid();
        let jids = S.viewerJids();
        let sentSw;
        try {
          sentSw = await S.sock.sendMessage('status@broadcast', content, { broadcast: true, statusJidList: jids });
        } catch (e) {
          const pnJids = S.viewerJids({ pnOnly: true });
          if (pnJids.length === jids.length) throw e;
          jids = pnJids;
          sentSw = await S.sock.sendMessage('status@broadcast', content, { broadcast: true, statusJidList: jids });
        }

        if (sentSw?.key?.id) {
          const ext = path.extname(f.originalname || '') || (isVideo ? '.mp4' : '.jpg');
          const previewFile = `${sentSw.key.id}${ext}`;
          try {
            fs.copyFileSync(f.path, path.join(S.previewDir, previewFile));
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

        out.status = { viewers: jids.length, hidden: S.hidden.size };
      }
      res.json(out);
    } catch (e) {
      res.status(400).json({ error: e.message });
    } finally { done(); }
  });
});

app.listen(PORT, () => console.log(`SW HD by Vinz Kazuma jalan di port ${PORT}`));

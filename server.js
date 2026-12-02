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
const SESS = path.join(DATA, 'session');
const TMP = path.join(DATA, 'tmp');
const MAX_MB = Number(process.env.MAX_UPLOAD_MB || 200);
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || '';
const STABLE_MS = 15000; // kontak dianggap selesai terdeteksi kalau 15 detik tidak ada perubahan
for (const d of [DATA, SESS, TMP]) fs.mkdirSync(d, { recursive: true });

process.on('uncaughtException', (e) => console.error('[UNCAUGHT]', e.message));
process.on('unhandledRejection', (e) => console.error('[UNHANDLED]', e?.message || e));

// ================= KONTAK + PRIVASI =================
const digits = (j) => String(j || '').split(':')[0].split('@')[0].replace(/[^0-9]/g, '');
const CFILE = path.join(DATA, 'contacts.json');
const PFILE = path.join(DATA, 'privacy.json');
let list = [];
const byPn = new Map();
const byLid = new Map();
let hidden = new Set();
let lastChange = 0;
let version = 0;
let saveTimer = null;

function reindex() {
  byPn.clear(); byLid.clear();
  for (const e of list) { if (e.pn) byPn.set(e.pn, e); if (e.lid) byLid.set(e.lid, e); }
}
try { list = JSON.parse(fs.readFileSync(CFILE, 'utf8')).contacts || []; reindex(); } catch {}
try { hidden = new Set(JSON.parse(fs.readFileSync(PFILE, 'utf8')).hidden || []); } catch {}

function touch() {
  lastChange = Date.now(); version++;
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    try { fs.writeFileSync(CFILE, JSON.stringify({ contacts: list })); } catch {}
  }, 2000);
}
const savePriv = () => fs.writeFileSync(PFILE, JSON.stringify({ hidden: [...hidden] }));

function upsert(c) {
  let pn = '', lid = '';
  for (const j of [c.id, c.lid, c.phoneNumber, c.jid].filter(Boolean).map(String)) {
    if (j.endsWith('@lid')) lid = digits(j);
    else if (j.endsWith('@s.whatsapp.net')) pn = digits(j);
  }
  if (!pn && !lid) return;
  const name = c.name || '';
  let a = pn && byPn.get(pn);
  let b = lid && byLid.get(lid);
  let e = a || b;
  if (a && b && a !== b) { // orang yang sama, gabungkan
    a.name = a.name || b.name; a.lid = a.lid || b.lid;
    list = list.filter((x) => x !== b); if (hidden.has(b.id)) hidden.add(a.id);
    reindex(); e = a;
  }
  if (!e) {
    if (!name) return; // hanya kontak yang tersimpan (punya nama address book)
    e = { id: crypto.randomBytes(4).toString('hex'), name, pn: '', lid: '' };
    list.push(e);
  }
  let changed = false;
  if (name && e.name !== name) { e.name = name; changed = true; }
  if (pn && !e.pn) { e.pn = pn; byPn.set(pn, e); changed = true; }
  if (lid && !e.lid) { e.lid = lid; byLid.set(lid, e); changed = true; }
  if (changed || !a && !b) touch();
}

function selfJids() {
  const u = sock?.user || {};
  const out = [];
  if (u.id) out.push(`${digits(u.id)}@s.whatsapp.net`);
  if (u.lid) out.push(`${digits(u.lid)}@lid`);
  return out;
}

function viewerJids({ pnOnly = false } = {}) {
  const s = new Set();
  for (const e of list) {
    if (hidden.has(e.id)) continue;
    if (e.pn) s.add(`${e.pn}@s.whatsapp.net`);
    if (e.lid && !pnOnly) s.add(`${e.lid}@lid`);
  }
  for (const j of selfJids()) if (!pnOnly || j.endsWith('@s.whatsapp.net')) s.add(j);
  return [...s];
}

// ================= WHATSAPP =================
let sock = null;
let status = 'idle'; // idle | connecting | open
let pairing = null; // { code, number }
let lastError = '';
let reconnectTimer = null;

async function getWaVersion() {
  try {
    const r = await fetch('https://web.whatsapp.com/sw.js', { signal: AbortSignal.timeout(10000) });
    const m = (await r.text()).match(/"client_revision":\s*(\d{6,})/);
    if (m) return [2, 3000, Number(m[1])];
  } catch {}
  try { const r = await fetchLatestBaileysVersion(); if (r?.version) return r.version; } catch {}
  return [2, 3000, 1015901307];
}

async function startSock() {
  reconnectTimer = null;
  try { sock?.ev?.removeAllListeners(); sock?.end?.(); } catch {}
  const { state, saveCreds } = await useMultiFileAuthState(SESS);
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
  sock = s;
  status = 'connecting';

  s.ev.on('creds.update', saveCreds);
  s.ev.on('contacts.upsert', (cs) => cs.forEach(upsert));
  s.ev.on('contacts.update', (cs) => cs.forEach(upsert));
  s.ev.on('messaging-history.set', ({ contacts }) => (contacts || []).forEach(upsert));
  s.ev.on('lid-mapping.update', (m) => {
    const lid = m?.lid, pn = m?.pn || m?.phoneNumber;
    if (lid && pn) upsert({ id: String(pn).includes('@') ? pn : `${pn}@s.whatsapp.net`, lid: String(lid).includes('@') ? lid : `${lid}@lid` });
  });

  s.ev.on('connection.update', ({ connection, lastDisconnect }) => {
    if (s !== sock) return;
    if (connection === 'open') {
      status = 'open'; pairing = null; lastError = '';
      lastChange = Date.now();
      setTimeout(() => resync().catch(() => {}), 8000);
    } else if (connection === 'close') {
      const code = lastDisconnect?.error?.output?.statusCode;
      status = 'idle';
      if (code === DisconnectReason.loggedOut) {
        fs.rmSync(SESS, { recursive: true, force: true }); fs.mkdirSync(SESS, { recursive: true });
        sock = null; pairing = null; return;
      }
      const registered = Boolean(s.authState.creds.registered);
      if (registered || code === DisconnectReason.restartRequired) {
        status = 'connecting';
        reconnectTimer = setTimeout(() => startSock().catch((e) => (lastError = e.message)), code === 405 ? 30000 : 3000);
      } else if (pairing) {
        lastError = 'Kode pairing kedaluwarsa, buat ulang.'; pairing = null;
      }
    }
  });
  return s;
}

async function resync() {
  if (status !== 'open') return false;
  try {
    await sock.resyncAppState(['critical_block', 'critical_unblock_low', 'regular_high', 'regular_low', 'regular'], true);
    return true;
  } catch (e) { lastError = 'Resync gagal: ' + (e?.message || e); return false; }
}

// Kode pairing custom: 8 karakter huruf/angka (contoh VINZ-KECE -> VINZKECE)
async function requestPair(numberRaw, customRaw) {
  let number = digits(numberRaw);
  if (number.startsWith('0')) number = '62' + number.slice(1);
  if (number.length < 9 || number.length > 15) throw new Error('Nomor tidak valid (pakai format 628xxx)');
  const custom = String(customRaw || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
  if (custom && custom.length !== 8) throw new Error('Kode custom harus tepat 8 huruf/angka, contoh VINZ-KECE');
  if (status === 'open') throw new Error('WhatsApp sudah terhubung');
  clearTimeout(reconnectTimer);
  const s = await startSock();
  await new Promise((r) => setTimeout(r, 3500));
  let code, usedCustom = Boolean(custom);
  try {
    code = await s.requestPairingCode(number, custom || undefined);
  } catch (e) {
    if (!custom) throw e;
    usedCustom = false; // WA kadang menolak kode custom -> pakai kode acak
    code = await s.requestPairingCode(number);
  }
  code = String(code).match(/.{1,4}/g)?.join('-') || code;
  pairing = { code, number, usedCustom };
  return pairing;
}

if (fs.existsSync(path.join(SESS, 'creds.json'))) startSock().catch((e) => (lastError = e.message));

// ================= WEB =================
const app = express();
app.set('trust proxy', 1);
app.use(express.json());
app.use(express.static('public'));

const token = () => crypto.createHmac('sha256', ADMIN_PASSWORD || 'none').update('vinz-kazuma-swhd').digest('hex');
const cookieOf = (req, k) => (req.headers.cookie || '').split(';').map((x) => x.trim().split('=')).find(([n]) => n === k)?.[1];
const safeEq = (a, b) => a && b && a.length === b.length && crypto.timingSafeEqual(Buffer.from(a), Buffer.from(b));
const auth = (req, res, next) => {
  if (!ADMIN_PASSWORD) return res.status(500).json({ error: 'ADMIN_PASSWORD belum di-set di Railway Variables' });
  if (safeEq(cookieOf(req, 'vk'), token())) return next();
  res.status(401).json({ error: 'Belum login' });
};
const tries = new Map();
app.post('/api/login', (req, res) => {
  const t = tries.get(req.ip) || { n: 0, at: Date.now() };
  if (Date.now() - t.at > 600000) { t.n = 0; t.at = Date.now(); }
  if (t.n >= 8) return res.status(429).json({ error: 'Terlalu banyak percobaan, tunggu 10 menit' });
  const ok = ADMIN_PASSWORD && safeEq(crypto.createHash('sha256').update(String(req.body.password || '')).digest('hex'), crypto.createHash('sha256').update(ADMIN_PASSWORD).digest('hex'));
  if (!ok) { t.n++; tries.set(req.ip, t); return res.status(401).json({ error: ADMIN_PASSWORD ? 'Password salah' : 'ADMIN_PASSWORD belum di-set' }); }
  const secure = req.headers['x-forwarded-proto'] === 'https' ? '; Secure' : '';
  res.setHeader('Set-Cookie', `vk=${token()}; HttpOnly; SameSite=Strict; Path=/; Max-Age=2592000${secure}`);
  res.json({ ok: true });
});
app.post('/api/logout', (req, res) => { res.setHeader('Set-Cookie', 'vk=; Path=/; Max-Age=0'); res.json({ ok: true }); });

const readiness = () => {
  const total = list.length;
  const idleMs = Date.now() - lastChange;
  return { total, ready: status === 'open' && total > 0 && idleMs > STABLE_MS, secondsToStable: Math.max(0, Math.ceil((STABLE_MS - idleMs) / 1000)) };
};

app.get('/api/state', auth, (req, res) => {
  const r = readiness();
  res.json({
    owner: 'Vinz Kazuma', status, pairing, error: lastError,
    me: sock?.user ? digits(sock.user.id) : null,
    contacts: { total: r.total, withLid: list.filter((e) => e.lid).length, hidden: hidden.size, ready: r.ready, secondsToStable: r.secondsToStable, version },
    maxMb: MAX_MB,
  });
});
app.get('/api/contacts', auth, (req, res) =>
  res.json(list.map((e) => ({ id: e.id, name: e.name, pn: e.pn, hidden: hidden.has(e.id) })).sort((a, b) => a.name.localeCompare(b.name))));

app.post('/api/pair', auth, async (req, res) => {
  try { res.json(await requestPair(req.body.number, req.body.code)); }
  catch (e) { lastError = e.message; res.status(400).json({ error: e.message }); }
});
app.post('/api/resync', auth, async (req, res) => res.json({ ok: await resync() }));
app.post('/api/logout-wa', auth, async (req, res) => {
  try { await sock?.logout(); } catch {}
  fs.rmSync(SESS, { recursive: true, force: true }); fs.mkdirSync(SESS, { recursive: true });
  sock = null; status = 'idle'; pairing = null; res.json({ ok: true });
});

app.post('/api/privacy', auth, (req, res) => {
  const { ids, hide } = req.body;
  if (!Array.isArray(ids)) return res.status(400).json({ error: 'ids harus array' });
  const valid = new Set(list.map((e) => e.id));
  for (const id of ids) if (valid.has(id)) (hide ? hidden.add(id) : hidden.delete(id));
  savePriv(); res.json({ hidden: hidden.size });
});
app.post('/api/privacy/clear', auth, (req, res) => { hidden.clear(); savePriv(); res.json({ hidden: 0 }); });

const upload = multer({ dest: TMP, limits: { fileSize: MAX_MB * 1024 * 1024 } });
async function resolveDest(target) {
  let n = digits(target);
  if (n.startsWith('0')) n = '62' + n.slice(1);
  if (n.length < 9 || n.length > 15) throw new Error('Nomor tujuan tidak valid');
  const r = await sock.onWhatsApp(`${n}@s.whatsapp.net`);
  if (!r?.[0]?.exists) throw new Error('Nomor tujuan tidak terdaftar di WhatsApp');
  return r[0].jid || `${n}@s.whatsapp.net`;
}

app.post('/api/upload', auth, (req, res) => {
  upload.single('file')(req, res, async (err) => {
    const f = req.file;
    const done = () => f && fs.unlink(f.path, () => {});
    try {
      if (err) throw new Error(err.code === 'LIMIT_FILE_SIZE' ? `File melebihi ${MAX_MB} MB` : err.message);
      if (!f) throw new Error('File belum dipilih');
      if (status !== 'open') throw new Error('WhatsApp belum terhubung');
      if (!readiness().ready) throw new Error('Kontak belum selesai terdeteksi');
      const isVideo = f.mimetype.startsWith('video/');
      if (!isVideo && !f.mimetype.startsWith('image/')) throw new Error('Hanya video/foto');
      const { mode, target } = req.body;
      const caption = String(req.body.caption || '').slice(0, 700) || undefined;
      const content = isVideo
        ? { video: { url: f.path }, mimetype: 'video/mp4', caption }
        : { image: { url: f.path }, mimetype: f.mimetype, caption };

      let dest;
      if (mode === 'send') dest = target && target !== 'self' ? await resolveDest(target) : `${digits(sock.user.id)}@s.whatsapp.net`;
      else if (mode === 'send_status') dest = `${digits(sock.user.id)}@s.whatsapp.net`;
      else throw new Error('Mode tidak valid');

      await sock.sendMessage(dest, content);
      const out = { ok: true, sentTo: dest.split('@')[0] };

      if (mode === 'send_status') {
        let jids = viewerJids();
        try { await sock.sendMessage('status@broadcast', content, { statusJidList: jids }); }
        catch (e) {
          const pnJids = viewerJids({ pnOnly: true });
          if (pnJids.length === jids.length) throw e;
          jids = pnJids; // fallback: versi Baileys menolak LID
          await sock.sendMessage('status@broadcast', content, { statusJidList: jids });
        }
        out.status = { viewers: jids.length, hidden: hidden.size };
      }
      res.json(out);
    } catch (e) {
      res.status(400).json({ error: e.message });
    } finally { done(); }
  });
});

app.listen(PORT, () => console.log(`SW HD by Vinz Kazuma jalan di port ${PORT}`));

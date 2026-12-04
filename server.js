import './patch-baileys.js';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { execFile } from 'child_process';
import express from 'express';
import multer from 'multer';
import pino from 'pino';
import makeWASocket, {
  proto,
  generateWAMessageFromContent,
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
const MAX_TAG_GROUPS = Number(process.env.MAX_TAG_GROUPS || 5);   // maksimal grup yang bisa di-tag per SW
const MAX_TAG_FRIENDS = Number(process.env.MAX_TAG_FRIENDS || 10); // maksimal teman yang bisa di-tag per SW
const IDLE_USER_MS = 60 * 60 * 1000; // folder pengguna yang tidak pernah login dibersihkan setelah 1 jam
const STABLE_MS = 15000;
const PAIR_TTL_MS = 90000; // masa berlaku kode pairing di web (ubah kalau perlu)
const SW_TTL_MS = 24 * 60 * 60 * 1000; // durasi SW 24 jam
const MSG_TTL_MS = 24 * 60 * 60 * 1000; // pesan keluar disimpan 24 jam di memori (untuk retry WhatsApp)

// Cache kecil berformat yang dipahami Baileys (get/set/del/flushAll) untuk hitungan retry pesan.
const makeCache = (ttl) => {
  const m = new Map();
  return {
    get: (k) => { const v = m.get(k); if (!v) return undefined; if (v.exp < Date.now()) { m.delete(k); return undefined; } return v.val; },
    set: (k, val) => { m.set(k, { val, exp: Date.now() + ttl }); },
    del: (k) => { m.delete(k); },
    flushAll: () => m.clear(),
  };
};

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

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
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
const partJid = (p) => {
  const c = [p?.phoneNumber, p?.jid, p?.id].filter(Boolean).map(String);
  const pn = c.find((j) => j.endsWith('@s.whatsapp.net'));
  if (pn) return `${digits(pn)}@s.whatsapp.net`;
  const lid = c.find((j) => j.endsWith('@lid'));
  return lid ? `${digits(lid)}@lid` : null;
};

class Sess {
  constructor(uid) {
    this.uid = uid;
    this.dir = path.join(USERS, uid);
    this.sessDir = path.join(this.dir, 'session');
    this.previewDir = path.join(this.dir, 'sw_previews');
    this.privDir = path.join(this.dir, 'privacy'); // privasi disimpan per nomor WA, TIDAK ikut terhapus saat logout
    fs.mkdirSync(this.sessDir, { recursive: true });
    fs.mkdirSync(this.previewDir, { recursive: true });
    this.cfile = path.join(this.dir, 'contacts.json');
    this.pfile = path.join(this.dir, 'privacy.json'); // format lama (id acak), hanya untuk migrasi
    this.sfile = path.join(this.dir, 'statuses.json');
    this.prefile = path.join(this.dir, 'prefs.json');
    this.list = []; this.byPn = new Map(); this.byLid = new Map();
    this.priv = []; this.privByPn = new Map(); this.privByLid = new Map(); this.privAcct = '';
    this.prefs = { tutHidden: false, uploadedOnce: false };
    this.statuses = [];
    this.lidMap = new Map(); // nomor -> LID (dikumpulkan dari kontak, anggota grup, dan pencarian)
    this.msgStore = new Map(); // id pesan -> { message, at }  (dipakai getMessage saat WhatsApp minta kirim ulang)
    this.retryCache = makeCache(10 * 60 * 1000);
    this.groupsCache = null; this.groupsAt = 0;
    this.myLid = '';
    this.lastChange = 0; this.version = 0; this.saveTimer = null;
    this.sock = null; this.status = 'idle'; this.pairing = null; this.lastError = ''; this.reconnectTimer = null;
    this.pairTimer = null; this.starting = false; this.retries = 0; this.lastSeen = Date.now();
    try { this.list = JSON.parse(fs.readFileSync(this.cfile, 'utf8')).contacts || []; this.reindex(); } catch {}
    try { this.prefs = { ...this.prefs, ...JSON.parse(fs.readFileSync(this.prefile, 'utf8')) }; } catch {}
    try { this.statuses = JSON.parse(fs.readFileSync(this.sfile, 'utf8')).statuses || []; } catch {}
    this.migrateLegacyPriv();
    this.loadPriv();
    this.cleanupStatuses();
    if (this.hasRegistered()) this.start().catch((e) => { this.lastError = e.message; this.scheduleReconnect(0); });
  }

  // ---------- util ----------
  hasRegistered() {
    try { return Boolean(JSON.parse(fs.readFileSync(path.join(this.sessDir, 'creds.json'), 'utf8')).registered); } catch { return false; }
  }
  accountPn() {
    const live = digits(this.sock?.user?.id || this.sock?.authState?.creds?.me?.id);
    if (live) return live;
    try { return digits(JSON.parse(fs.readFileSync(path.join(this.sessDir, 'creds.json'), 'utf8'))?.me?.id); } catch { return ''; }
  }
  reindex() {
    this.byPn.clear(); this.byLid.clear();
    for (const e of this.list) { if (e.pn) this.byPn.set(e.pn, e); if (e.lid) this.byLid.set(e.lid, e); }
  }
  touch() {
    this.lastChange = Date.now(); this.version++;
    if (this.saveTimer) return;
    this.saveTimer = setTimeout(() => { this.saveTimer = null; this.flushContacts(); }, 2000);
  }
  flushContacts() {
    try { fs.writeFileSync(this.cfile, JSON.stringify({ contacts: this.list })); } catch {}
  }
  // Simpan pesan yang kita kirim. TANPA ini, saat HP penerima gagal membuka pesan (sesi enkripsi baru),
  // WhatsApp minta kirim ulang tapi bot tidak punya isinya -> penerima mentok \"Menunggu pesan ini\" / SW tidak muncul.
  remember(id, message) {
    if (!id || !message) return;
    this.msgStore.set(id, { message, at: Date.now() });
    if (this.msgStore.size > 1000) {
      const cut = Date.now() - MSG_TTL_MS;
      for (const [k, v] of this.msgStore) { if (this.msgStore.size > 800 || v.at < cut) this.msgStore.delete(k); else break; }
    }
  }
  savePrefs() { try { fs.writeFileSync(this.prefile, JSON.stringify(this.prefs)); } catch {} }
  saveStatuses() {
    try { fs.writeFileSync(this.sfile, JSON.stringify({ statuses: this.statuses }, null, 2)); } catch {}
  }

  // ---------- PRIVASI (permanen, per nomor WA, kunci = nomor/LID bukan id acak) ----------
  privPath(pn) { return path.join(this.privDir, `${pn}.json`); }
  reindexPriv() {
    this.privByPn.clear(); this.privByLid.clear();
    for (const r of this.priv) { if (r.pn) this.privByPn.set(r.pn, r); if (r.lid) this.privByLid.set(r.lid, r); }
  }
  loadPriv() {
    this.priv = []; this.privAcct = this.accountPn();
    if (this.privAcct) { try { this.priv = JSON.parse(fs.readFileSync(this.privPath(this.privAcct), 'utf8')).entries || []; } catch {} }
    this.reindexPriv(); this.version++;
  }
  savePriv() {
    const pn = this.privAcct || this.accountPn();
    if (!pn) return;
    try {
      fs.mkdirSync(this.privDir, { recursive: true });
      const f = this.privPath(pn);
      fs.writeFileSync(f + '.tmp', JSON.stringify({ entries: this.priv }));
      fs.renameSync(f + '.tmp', f);
    } catch (e) { console.error('[PRIVASI] gagal simpan:', e.message); }
  }
  migrateLegacyPriv() {
    try {
      if (!fs.existsSync(this.pfile)) return;
      const pn = this.accountPn();
      if (!pn) return;
      const ids = new Set(JSON.parse(fs.readFileSync(this.pfile, 'utf8')).hidden || []);
      let cur = [];
      try { cur = JSON.parse(fs.readFileSync(this.privPath(pn), 'utf8')).entries || []; } catch {}
      for (const e of this.list) {
        if (!ids.has(e.id)) continue;
        if (cur.some((r) => (e.pn && r.pn === e.pn) || (e.lid && r.lid === e.lid))) continue;
        cur.push({ pn: e.pn || '', lid: e.lid || '', name: e.name || '' });
      }
      fs.mkdirSync(this.privDir, { recursive: true });
      fs.writeFileSync(this.privPath(pn), JSON.stringify({ entries: cur }));
      fs.rmSync(this.pfile, { force: true });
      console.log(`[MIGRASI] privasi lama dipindah ke format permanen (${cur.length} kontak)`);
    } catch (e) { console.error('[MIGRASI privasi] gagal:', e.message); }
  }
  isHidden(e) { return Boolean((e.pn && this.privByPn.has(e.pn)) || (e.lid && this.privByLid.has(e.lid))); }
  isHiddenJid(j) {
    const d = digits(j), lid = String(j).endsWith('@lid');
    const e = lid ? this.byLid.get(d) : this.byPn.get(d);
    if (e && this.isHidden(e)) return true;
    return lid ? this.privByLid.has(d) : this.privByPn.has(d);
  }
  hiddenCount() { let n = 0; for (const e of this.list) if (this.isHidden(e)) n++; return n; }
  setHidden(e, hide) {
    if (hide) {
      const r = (e.pn && this.privByPn.get(e.pn)) || (e.lid && this.privByLid.get(e.lid));
      if (r) { r.pn = r.pn || e.pn || ''; r.lid = r.lid || e.lid || ''; r.name = e.name || r.name; }
      else this.priv.push({ pn: e.pn || '', lid: e.lid || '', name: e.name || '' });
    } else {
      this.priv = this.priv.filter((r) => !((e.pn && r.pn === e.pn) || (e.lid && r.lid === e.lid)));
    }
    this.reindexPriv();
  }
  clearPriv() { this.priv = []; this.reindexPriv(); this.savePriv(); }
  syncPrivKeys(e) {
    const r = (e.pn && this.privByPn.get(e.pn)) || (e.lid && this.privByLid.get(e.lid));
    if (!r) return;
    let ch = false;
    if (e.pn && !r.pn) { r.pn = e.pn; ch = true; }
    if (e.lid && !r.lid) { r.lid = e.lid; ch = true; }
    if (ch) { this.reindexPriv(); this.savePriv(); }
  }

  // ---------- SW aktif ----------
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
      const lidOnly = allJids.filter((j) => j.endsWith('@lid'));
      const attempts = [{ key, jids: allJids }];
      if (lidOnly.length && lidOnly.length !== allJids.length) attempts.push({ key, jids: lidOnly });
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

  // ---------- kontak ----------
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
    if (changed) { this.syncPrivKeys(e); this.touch(); }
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
  // extra = anggota grup yang di-tag (tetap menghormati privasi), force = teman yang di-tag (selalu ikut).
  viewerJids({ pnOnly = false, extra = [], force = [] } = {}) {
    const s = new Set();
    const myPn = digits(this.sock?.user?.id || this.sock?.authState?.creds?.me?.id);
    if (myPn) s.add(`${myPn}@s.whatsapp.net`); // pengirim sendiri selalu ikut supaya SW terlihat di HP sendiri
    else for (const j of this.selfJids()) if (j.endsWith('@s.whatsapp.net') || !pnOnly) s.add(j);
    for (const e of this.list) {
      if (this.isHidden(e)) continue;
      if (e.pn) s.add(`${e.pn}@s.whatsapp.net`);
      else if (e.lid && !pnOnly) s.add(`${e.lid}@lid`);
    }
    for (const j of extra) {
      if (pnOnly && !j.endsWith('@s.whatsapp.net')) continue;
      if (!this.isHiddenJid(j)) s.add(j);
    }
    for (const j of force) if (!pnOnly || j.endsWith('@s.whatsapp.net')) s.add(j);
    return [...s];
  }

  readiness() {
    const total = this.list.length;
    const idleMs = Date.now() - this.lastChange;
    return { total, ready: this.status === 'open' && total > 0 && idleMs > STABLE_MS, secondsToStable: Math.max(0, Math.ceil((STABLE_MS - idleMs) / 1000)) };
  }

  // ---------- GRUP (untuk fitur tag) ----------
  async fetchGroups(force = false) {
    if (this.status !== 'open' || !this.sock) throw new Error('WhatsApp belum terhubung.');
    if (!force && this.groupsCache && Date.now() - this.groupsAt < 60000) return this.groupsCache;
    const all = await this.sock.groupFetchAllParticipating();
    this.groupsCache = Object.values(all || {})
      .map((g) => ({ id: g.id, name: g.subject || '(tanpa nama)', size: (g.participants || []).length, participants: g.participants || [] }))
      .sort((a, b) => a.name.localeCompare(b.name));
    this.groupsAt = Date.now();
    return this.groupsCache;
  }

  // ---------- koneksi (dibuat supaya TIDAK logout sendiri) ----------
  scheduleReconnect(code) {
    clearTimeout(this.reconnectTimer);
    if (code === DisconnectReason.restartRequired) this.retries = 0; else this.retries++;
    const base = code === 405 ? 30000 : code === DisconnectReason.connectionReplaced ? 20000 : 3000;
    const delay = code === DisconnectReason.restartRequired ? 800 : Math.min(60000, base * 2 ** Math.min(this.retries - 1, 4));
    this.status = 'connecting';
    this.reconnectTimer = setTimeout(() => {
      this.start().catch((e) => { this.lastError = e?.message || String(e); this.scheduleReconnect(0); });
    }, delay);
  }
  // Dipanggil tiap menit: kalau bot terputus dan tidak ada jadwal reconnect, hidupkan lagi.
  watchdog() {
    if (this.status !== 'idle' || this.reconnectTimer || this.starting || this.pairing) return;
    if (this.hasRegistered()) this.scheduleReconnect(0);
  }

  async start() {
    this.reconnectTimer = null;
    this.starting = true;
    try {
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
        keepAliveIntervalMs: 25000,
        connectTimeoutMs: 60000,
        retryRequestDelayMs: 500,
        msgRetryCounterCache: this.retryCache,
        getMessage: async (key) => this.msgStore.get(key?.id)?.message,
      });
      this.sock = s; this.status = 'connecting';

      s.ev.on('creds.update', (upd) => {
        if (upd?.me?.lid) this.myLid = digits(upd.me.lid);
        saveCreds(upd);
      });
      s.ev.on('messages.upsert', ({ messages }) => {
        for (const m of messages || []) if (m?.key?.fromMe && m.message) this.remember(m.key.id, m.message);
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
          this.status = 'open'; this.pairing = null; this.lastError = ''; this.lastChange = Date.now(); this.retries = 0;
          clearTimeout(this.pairTimer); this.pairTimer = null;
          this.loadPriv(); // muat privasi milik nomor ini (tetap ada walau pernah logout)
          this.resolveSelfLid().catch(() => {});
          setTimeout(() => this.resync().catch(() => {}), 8000);
        } else if (connection === 'close') {
          const code = lastDisconnect?.error?.output?.statusCode;
          this.status = 'idle';
          // Satu-satunya alasan sesi dihapus: WhatsApp sendiri bilang perangkat ini sudah di-logout (dari HP / tombol Keluar).
          if (code === DisconnectReason.loggedOut) {
            this.wipe({ resetPrefs: Boolean(s.authState?.creds?.registered) }); return;
          }
          const registered = Boolean(s.authState.creds.registered);
          if (registered || code === DisconnectReason.restartRequired) {
            console.log(`[WA ${this.uid.slice(0, 6)}] terputus (kode ${code ?? '?'}), menyambung ulang…`);
            this.scheduleReconnect(code);
          } else if (this.pairing) {
            clearTimeout(this.pairTimer); this.pairTimer = null;
            this.lastError = 'Kode pairing kedaluwarsa, buat ulang.'; this.pairing = null;
          }
        }
      });
      return s;
    } finally { this.starting = false; }
  }
  // resetPrefs=true -> logout beneran: tutorial muncul lagi seperti pengguna baru. Privasi TIDAK dihapus.
  wipe({ resetPrefs = true } = {}) {
    clearTimeout(this.pairTimer); this.pairTimer = null;
    clearTimeout(this.reconnectTimer); this.reconnectTimer = null;
    try { this.sock?.ev?.removeAllListeners(); this.sock?.end?.(); } catch {}
    fs.rmSync(this.sessDir, { recursive: true, force: true }); fs.mkdirSync(this.sessDir, { recursive: true });
    fs.rmSync(this.previewDir, { recursive: true, force: true }); fs.mkdirSync(this.previewDir, { recursive: true });
    this.sock = null; this.status = 'idle'; this.pairing = null; this.myLid = ''; this.retries = 0;
    this.list = []; this.reindex(); this.statuses = []; this.groupsCache = null;
    this.priv = []; this.reindexPriv(); // hanya dikosongkan di memori, file privasi tetap ada
    try { fs.rmSync(this.cfile, { force: true }); fs.rmSync(this.sfile, { force: true }); } catch {}
    if (resetPrefs) { this.prefs = { tutHidden: false, uploadedOnce: false }; try { fs.rmSync(this.prefile, { force: true }); } catch {} }
    this.version++;
  }
  // Batalkan proses pairing yang lagi jalan (tombol "Batal" / kode basi)
  cancelPair() {
    clearTimeout(this.pairTimer); this.pairTimer = null;
    if (this.status === 'open') return;
    if (this.sock?.authState?.creds?.registered) { this.pairing = null; this.lastError = ''; return; }
    this.wipe({ resetPrefs: false });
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

// Bot dihidupkan lagi otomatis setelah server restart / redeploy (tidak perlu buka web dulu).
(async () => {
  for (const uid of fs.readdirSync(USERS)) {
    if (!/^[a-f0-9]{24}$/.test(uid)) continue;
    try {
      if (fs.existsSync(path.join(USERS, uid, 'session', 'creds.json'))) { getSess(uid); await sleep(1500); }
    } catch (e) { console.error('[BOOT] gagal memuat sesi', uid, e?.message || e); }
  }
  console.log(`[BOOT] ${sessions.size} sesi WhatsApp dimuat`);
})();

setInterval(() => {
  for (const s of sessions.values()) { s.cleanupStatuses(); s.watchdog(); }
}, 60 * 1000);

// Bersihkan folder pengguna yang cuma buka web tapi tidak pernah login (supaya slot tidak penuh).
setInterval(() => {
  const now = Date.now();
  for (const uid of fs.readdirSync(USERS)) {
    try {
      const dir = path.join(USERS, uid);
      const s = sessions.get(uid);
      if (fs.existsSync(path.join(dir, 'session', 'creds.json')) && (s?.hasRegistered() ?? true)) continue;
      if (fs.existsSync(path.join(dir, 'privacy'))) continue; // pernah login: simpan privasinya
      const seen = s ? s.lastSeen : fs.statSync(dir).mtimeMs;
      if (s?.pairing || now - seen < IDLE_USER_MS) continue;
      try { s?.sock?.end?.(); } catch {}
      sessions.delete(uid);
      fs.rmSync(dir, { recursive: true, force: true });
    } catch {}
  }
}, 10 * 60 * 1000);

// Simpan kontak yang belum tertulis saat server dimatikan (redeploy).
const shutdown = () => { for (const s of sessions.values()) { try { s.flushContacts(); } catch {} } process.exit(0); };
process.on('SIGTERM', shutdown);
process.on('SIGINT', shutdown);

// ================= WEB (tanpa password) =================
const app = express();
app.set('trust proxy', 1);
app.use(express.json());
app.use(express.static('public'));

const cookieOf = (req, k) => (req.headers.cookie || '').split(';').map((x) => x.trim().split('=')).find(([n]) => n === k)?.[1];
const secureFlag = (req) => (req.headers['x-forwarded-proto'] === 'https' ? '; Secure' : '');
const setCookie = (res, req, name, val, age) => {
  const prev = res.getHeader('Set-Cookie') || [];
  res.setHeader('Set-Cookie', [].concat(prev, `${name}=${val}; HttpOnly; SameSite=Strict; Path=/; Max-Age=${age}${secureFlag(req)}`));
};

// Tidak ada login: tiap browser otomatis dapat sesi sendiri lewat cookie (vk_uid).
const auth = (req, res, next) => {
  let uid = cookieOf(req, 'vk_uid');
  if (!/^[a-f0-9]{24}$/.test(uid || '')) {
    if (fs.readdirSync(USERS).length >= MAX_USERS) return res.status(503).json({ error: 'Server penuh, coba lagi nanti' });
    uid = crypto.randomBytes(12).toString('hex');
    setCookie(res, req, 'vk_uid', uid, 31536000);
  } else if (!fs.existsSync(path.join(USERS, uid)) && fs.readdirSync(USERS).length >= MAX_USERS) {
    return res.status(503).json({ error: 'Server penuh, coba lagi nanti' });
  }
  req.S = getSess(uid);
  req.S.lastSeen = Date.now();
  next();
};

// Karena tanpa password, minta kode pairing dibatasi per IP supaya web ini tidak bisa dipakai
// untuk membanjiri nomor orang lain dengan notifikasi pairing.
const pairTries = new Map();
const pairLimit = (req, res, next) => {
  const now = Date.now();
  const t = pairTries.get(req.ip) || { n: 0, at: now };
  if (now - t.at > 600000) { t.n = 0; t.at = now; }
  if (t.n >= 10) return res.status(429).json({ error: 'Terlalu banyak permintaan kode, tunggu beberapa menit' });
  t.n++; pairTries.set(req.ip, t);
  next();
};
setInterval(() => { const now = Date.now(); for (const [ip, t] of pairTries) if (now - t.at > 600000) pairTries.delete(ip); }, 600000);

app.get('/api/state', auth, (req, res) => {
  const S = req.S, r = S.readiness();
  res.json({
    owner: 'Vinz Kazuma', status: S.status,
    pairing: S.pairing && { ...S.pairing, secondsLeft: Math.max(0, Math.ceil((S.pairing.expiresAt - Date.now()) / 1000)) },
    error: S.lastError,
    me: S.sock?.user ? digits(S.sock.user.id) : null,
    contacts: { total: r.total, withLid: S.list.filter((e) => e.lid).length, hidden: S.hiddenCount(), ready: r.ready, secondsToStable: r.secondsToStable, version: S.version },
    maxMb: MAX_MB, maxTagGroups: MAX_TAG_GROUPS, maxTagFriends: MAX_TAG_FRIENDS,
    tutHidden: Boolean(S.prefs.tutHidden),
  });
});
// Kontak yang diprivasi selalu di urutan paling atas
app.get('/api/contacts', auth, (req, res) =>
  res.json(req.S.list
    .map((e) => ({ id: e.id, name: e.name, pn: e.pn, hidden: req.S.isHidden(e) }))
    .sort((a, b) => (b.hidden - a.hidden) || a.name.localeCompare(b.name))));

app.get('/api/groups', auth, async (req, res) => {
  try {
    const gs = await req.S.fetchGroups(req.query.refresh === '1');
    res.json(gs.map(({ id, name, size }) => ({ id, name, size })));
  } catch (e) { res.status(400).json({ error: e.message }); }
});

// Tutorial: sembunyikan / tampilkan (tersimpan di server, bertahan walau web di-refresh)
app.post('/api/tutorial', auth, (req, res) => {
  req.S.prefs.tutHidden = req.body?.hidden === true;
  req.S.savePrefs();
  res.json({ tutHidden: req.S.prefs.tutHidden });
});

app.post('/api/pair', auth, pairLimit, async (req, res) => {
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
  const byId = new Map(req.S.list.map((e) => [e.id, e]));
  for (const id of ids) { const e = byId.get(id); if (e) req.S.setHidden(e, Boolean(hide)); }
  req.S.savePriv(); res.json({ hidden: req.S.hiddenCount() });
});
app.post('/api/privacy/clear', auth, (req, res) => { req.S.clearPriv(); res.json({ hidden: 0 }); });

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
    // Kalau hampir semua penerima terbuang (tersisa cuma diri sendiri), berarti pengecekannya yang salah, bukan kontaknya.
    if (!out.length || (out.length <= 1 && jids.length > 1)) { console.log('[CEK SESI] hasil tidak masuk akal, daftar asli dipakai'); return { jids, dropped: 0, checked: false }; }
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

// ---- ALAMAT PENONTON: nomor (PN) vs LID ----
// Akun WhatsApp sekarang bermigrasi ke LID. Untuk kontak yang sudah migrasi, WhatsApp mengembalikan DAFTAR PERANGKAT KOSONG
// kalau ditanya lewat nomor -> SW hanya dikirim ke perangkat sendiri (muncul di HP sendiri, tidak di HP orang lain).
// Solusi: bangun juga daftar penonton versi LID (tidak boleh campur nomor+LID), lalu pilih versi yang
// benar-benar menghasilkan perangkat penonton paling banyak (dicek langsung ke server sebelum kirim).
async function toLid(S, jid) {
  const d = digits(jid);
  if (String(jid).endsWith('@lid')) return d;
  const myPn = digits(S.sock?.user?.id);
  if (d === myPn) return S.myLid || '';
  const known = S.byPn.get(d)?.lid || S.lidMap.get(d);
  if (known) return known;
  try {
    const m = await S.sock?.signalRepository?.lidMapping?.getLIDForPN?.(`${d}@s.whatsapp.net`);
    if (m) { const l = digits(m); S.lidMap.set(d, l); return l; }
  } catch {}
  return '';
}
async function buildLidList(S, jids) {
  const out = new Set(), missing = [];
  for (const j of jids) {
    const l = await toLid(S, j);
    if (l) out.add(`${l}@lid`); else missing.push(j);
  }
  // Sisa yang belum ketahuan LID-nya: tanya server (best-effort, dibatasi)
  const ask = missing.filter((j) => j.endsWith('@s.whatsapp.net')).slice(0, 100);
  for (const part of chunk(ask, 25)) {
    try {
      const res = await S.sock.onWhatsApp(...part);
      for (const r of res || []) {
        const pn = digits(r?.jid), l = digits(r?.lid);
        if (pn && l) { S.lidMap.set(pn, l); out.add(`${l}@lid`); }
      }
    } catch {}
  }
  return [...out];
}
// Hitung berapa orang (selain diri sendiri) yang perangkatnya ditemukan server untuk daftar ini.
async function countReachable(S, jids) {
  if (typeof S.sock?.getUSyncDevices !== 'function') return -1;
  const me = new Set([digits(S.sock.user?.id), S.myLid].filter(Boolean));
  const users = new Set();
  try {
    for (const part of chunk(jids, 40)) {
      const devs = await S.sock.getUSyncDevices(part, false, false);
      for (const d of devs || []) {
        const u = String(d.user ?? d.jid ?? '').split('@')[0].split(':')[0];
        if (u && !me.has(u)) users.add(u);
      }
    }
  } catch (e) { console.error('[CEK PENONTON] gagal:', e?.message || e); return -1; }
  return users.size;
}

async function sendStatusResilient(S, content, { extra = [], force = [], mentionNodes = null } = {}) {
  await S.resolveSelfLid();
  const pnRaw = S.viewerJids({ pnOnly: true, extra, force });
  const mixedRaw = S.viewerJids({ extra, force });

  // Percobaan 1: hanya nomor (PN) yang sudah dibersihkan dari kontak bermasalah (+ penanda tag kalau ada).
  // Percobaan 2 (hanya kalau pakai tag): sama, tapi tanpa penanda tag -> SW tetap tayang walau WhatsApp menolak tag-nya.
  // Percobaan 3 (hanya kalau ada kontak yang cuma punya LID): ditambah LID.
  // Percobaan pertama memakai SEMUA kontak (tidak ada yang dibuang diam-diam).
  // Pembersihan kontak bermasalah baru dilakukan kalau WhatsApp menolak karena \"No sessions\".
  let skipped = 0, cleaned = false;
  const lidRaw = await buildLidList(S, mixedRaw);
  const nPn = await countReachable(S, pnRaw);
  const nLid = lidRaw.length > 1 ? await countReachable(S, lidRaw) : -1;
  const preferLid = nLid > nPn;
  console.log(`[SW] penonton terdeteksi server: via nomor=${nPn} dari ${pnRaw.length}, via LID=${nLid} dari ${lidRaw.length} -> pakai ${preferLid ? 'LID' : 'nomor'}`);
  const mkTries = (jids) => [{ jids, nodes: mentionNodes }, ...(mentionNodes ? [{ jids, nodes: null, degraded: true }] : [])];
  const tries = preferLid ? [...mkTries(lidRaw), ...mkTries(pnRaw)] : [...mkTries(pnRaw), ...(lidRaw.length > 1 ? mkTries(lidRaw) : [])];
  if (mixedRaw.length !== pnRaw.length) tries.push({ jids: mixedRaw, nodes: null });
  const reach = Math.max(nPn, nLid);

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
    for (let ti = 0; ti < tries.length; ti++) {
      const t = tries[ti];
      const jids = t.jids;
      if (S.status !== 'open') break;
      try {
        // Reset memori sender-key status supaya kunci SW dibagikan ulang ke semua penonton.
        try { await S.sock.authState.keys.set({ 'sender-key-memory': { 'status@broadcast': null } }); } catch {}

        const sent = await S.sock.sendMessage('status@broadcast', content, { broadcast: true, statusJidList: jids, ...(t.nodes ? { additionalNodes: t.nodes } : {}) });
        const id = sent?.key?.id;
        // Tunggu sampai 25 detik (SW video + ratusan penerima butuh waktu)
        for (let i = 0; i < 83 && id && !acks.has(id) && !receipts.has(id); i++) await sleep(300);
        const ack = id ? acks.get(id) : null;
        const delivered = id ? (receipts.get(id)?.size || 0) : 0;
        console.log(`[SW] terkirim id=${id} penerima=${jids.length} ack=${ack ? JSON.stringify(ack) : 'belum ada'} diterima=${delivered}`);
        if (ack?.error) throw new Error(`Ditolak server WhatsApp (kode ${ack.error})`);
        if (!ack && !delivered) console.error('[SW] PERINGATAN: server WhatsApp tidak membalas, SW kemungkinan tidak tayang.');
        return { sent, jids, reach, skipped, acked: !!ack || delivered > 0, delivered, tagDegraded: Boolean(t.degraded) };
      } catch (e) {
        errs.push(e);
        if (isSessionErr(e) && !cleaned) {
          cleaned = true;
          const pn = await filterSendable(S.sock, pnRaw);
          if (pn.checked) { skipped = pn.dropped; tries.splice(ti + 1, 0, { jids: pn.jids, nodes: mentionNodes }); }
        }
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

// ================= TAG GRUP / TEMAN DI SW =================
// Teman: nomor ditulis sebagai @nomor di caption + dimasukkan ke mentionedJid, dan ikut jadi penonton walau diprivasi
//        (kamu sengaja men-tag mereka).
// Grup : semua anggota grup ikut jadi penonton (kecuali yang kamu privasi), lalu bot mengirim "mention SW"
//        ke grup tersebut supaya muncul di grup.
// Semua langkah tag bersifat best-effort: kalau WhatsApp menolak, SW-nya TETAP tayang dan alasannya dilaporkan.
const GROUP_MENTION_SUPPORTED = (() => { try { return 'groupStatusMentionMessage' in proto.Message.prototype; } catch { return false; } })();
const STATUS_MENTION_TYPE = proto?.Message?.ProtocolMessage?.Type?.STATUS_MENTION_MESSAGE ?? 25;
const parseIds = (v, max) => {
  let a = v;
  if (typeof v === 'string') { try { a = JSON.parse(v); } catch { a = []; } }
  return Array.isArray(a) ? [...new Set(a.map(String))].slice(0, max + 1) : [];
};
async function resolveTags(S, body) {
  const gIds = parseIds(body.tagGroups, MAX_TAG_GROUPS), fIds = parseIds(body.tagFriends, MAX_TAG_FRIENDS);
  if (gIds.length > MAX_TAG_GROUPS) throw new Error(`Maksimal tag ${MAX_TAG_GROUPS} grup per SW`);
  if (fIds.length > MAX_TAG_FRIENDS) throw new Error(`Maksimal tag ${MAX_TAG_FRIENDS} teman per SW`);
  const friends = S.list.filter((e) => fIds.includes(e.id));
  if (friends.length !== fIds.length) throw new Error('Ada teman yang di-tag tidak ditemukan, muat ulang daftar kontak.');
  let groups = [];
  if (gIds.length) {
    const all = await S.fetchGroups(true);
    groups = all.filter((g) => gIds.includes(g.id));
    if (groups.length !== gIds.length) throw new Error('Ada grup yang di-tag tidak ditemukan (mungkin sudah keluar dari grup), muat ulang daftar grup.');
  }
  const me = digits(S.sock?.user?.id), myLid = S.myLid;
  const extra = new Set();
  let unreachable = 0;
  for (const g of groups) {
    for (const p of g.participants) {
      let j = partJid(p);
      if (!j) { unreachable++; continue; }
      const d = digits(j);
      if (d === me || d === myLid) continue;
      // catat pasangan nomor <-> LID dari data anggota grup
      const pPn = [p?.phoneNumber, p?.jid, p?.id].filter(Boolean).map(String).find((x) => x.endsWith('@s.whatsapp.net'));
      const pLid = [p?.lid, p?.id].filter(Boolean).map(String).find((x) => x.endsWith('@lid'));
      if (pPn && pLid) S.lidMap.set(digits(pPn), digits(pLid));
      if (j.endsWith('@lid')) { const known = S.byLid.get(d); if (known?.pn) j = `${known.pn}@s.whatsapp.net`; }
      extra.add(j); // yang cuma punya LID tetap ikut (dipakai di daftar penonton versi LID)
    }
  }
  const force = friends.map((e) => (e.pn ? `${e.pn}@s.whatsapp.net` : `${e.lid}@lid`));
  return { groups, friends, extra: [...extra], force, unreachable };
}
function withMentionText(caption, friends) {
  if (!friends.length) return caption;
  const tags = friends.map((e) => '@' + (e.pn || e.lid)).filter((t) => !(caption || '').includes(t)).join(' ');
  if (!tags) return caption;
  const base = (caption || '').slice(0, Math.max(0, 700 - tags.length - 1));
  return [base, tags].filter(Boolean).join('\n');
}
const mentionedUsersNode = (jids) => jids.length
  ? [{ tag: 'meta', attrs: {}, content: [{ tag: 'mentioned_users', attrs: {}, content: jids.map((jid) => ({ tag: 'to', attrs: { jid } })) }] }]
  : null;
// Kirim "pemberitahuan mention SW" ke tiap grup (is_group_status_mention) dan tiap teman (is_status_mention).
// Tiap pesan ditunggu balasan (ack) dari server WhatsApp, jadi laporan "terkirim" benar-benar berdasarkan balasan WA,
// bukan cuma karena pesan sudah dilempar ke jaringan.
const USER_MENTION_SUPPORTED = (() => { try { return 'statusMentionMessage' in proto.Message.prototype; } catch { return false; } })();
function waitAck(sock, id, ms = 10000) {
  return new Promise((resolve) => {
    let done = false;
    const fin = (v) => { if (done) return; done = true; clearTimeout(t); try { sock.ws?.off?.('CB:ack,class:message', h); } catch {} resolve(v); };
    const h = (node) => { if (node?.attrs?.id === id) fin(node.attrs); };
    const t = setTimeout(() => fin(null), ms);
    try { sock.ws?.on?.('CB:ack,class:message', h); } catch { fin(null); }
  });
}
async function sendMentionNotices(S, sentKey, groups, friends) {
  const res = { groupsOk: [], friendsOk: [], fail: [] };
  const targets = [
    ...groups.map((g) => ({ jid: g.id, name: g.name, kind: 'group' })),
    ...friends.map((e) => ({ jid: e.pn ? `${e.pn}@s.whatsapp.net` : `${e.lid}@lid`, name: e.name, kind: 'friend' })),
  ];
  for (const t of targets) {
    const field = t.kind === 'group' ? 'groupStatusMentionMessage' : 'statusMentionMessage';
    if (!(t.kind === 'group' ? GROUP_MENTION_SUPPORTED : USER_MENTION_SUPPORTED)) {
      res.fail.push({ name: t.name, why: 'versi Baileys belum mendukung tipe pesan mention SW ini' }); continue;
    }
    try {
      await sleep(2500);
      const msg = generateWAMessageFromContent(t.jid, {
        [field]: { message: { protocolMessage: { key: sentKey, type: STATUS_MENTION_TYPE } } },
        messageContextInfo: { messageSecret: crypto.randomBytes(32) },
      }, { userJid: S.sock.user.id });
      S.remember(msg.key.id, msg.message); // supaya bisa dikirim ulang kalau penerima gagal membuka
      // Paksa kunci enkripsi dibagikan ulang ke semua anggota grup (penyebab \"Menunggu pesan ini\")
      if (t.kind === 'group') { try { await S.sock.authState.keys.set({ 'sender-key-memory': { [t.jid]: null } }); } catch {} }
      const ackP = waitAck(S.sock, msg.key.id);
      await S.sock.relayMessage(t.jid, msg.message, {
        messageId: msg.key.id,
        additionalNodes: [{ tag: 'meta', attrs: t.kind === 'group' ? { is_group_status_mention: 'true' } : { is_status_mention: 'true' } }],
      });
      const ack = await ackP;
      console.log(`[TAG ${t.kind}] ${t.name} ack=${ack ? JSON.stringify(ack) : 'tidak ada'}`);
      if (!ack) throw new Error('WhatsApp tidak membalas');
      if (ack.error) throw new Error(`ditolak WhatsApp (kode ${ack.error})`);
      (t.kind === 'group' ? res.groupsOk : res.friendsOk).push(t.name);
    } catch (e) {
      console.error('[TAG] gagal:', t.name, e?.message || e);
      res.fail.push({ name: t.name, why: e?.message || 'gagal' });
    }
  }
  return res;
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
      let caption = String(req.body.caption || '').slice(0, 700) || undefined;
      const tags = mode === 'send_status' ? await resolveTags(S, req.body) : { groups: [], friends: [], extra: [], force: [], unreachable: 0 };
      if (tags.friends.length) caption = withMentionText(caption, tags.friends);
      const mentions = tags.friends.length ? tags.force : undefined;
      const swExtra = mode === 'send_status' ? {
        ...(mentions ? { mentions } : {}),
        ...(tags.groups.length ? { contextInfo: { groupMentions: tags.groups.map((g) => ({ groupJid: g.id, groupSubject: g.name })) } } : {}),
      } : {};
      sendPath = f.path;
      if (isVideo) sendPath = (await normalizeVideo(f.path)).path;
      const content = isVideo
        ? { video: { url: sendPath }, mimetype: 'video/mp4', caption, ...swExtra }
        : { image: { url: sendPath }, mimetype: f.mimetype, caption, ...swExtra };
      const selfJid = `${digits(S.sock.user.id)}@s.whatsapp.net`;

      let dest;
      if (mode === 'send') dest = target && target !== 'self' ? await resolveDest(S.sock, target) : selfJid;
      else if (mode === 'send_status') dest = selfJid;
      else throw new Error('Mode tidak valid');

      if (mode === 'send') {
        try { await sendDirect(S.sock, dest, content); } catch (e) { throw stageErr('kirim ke chat', e); }
      } else {
        // Mode SW: salinan ke chat sendiri hanya bonus, kalau gagal tidak boleh menggagalkan SW
        try { const { mentions: _m1, contextInfo: _m2, ...plain } = content; await sendDirect(S.sock, dest, plain); }
        catch (e) { console.error('[UPLOAD] salinan ke chat sendiri gagal (dilewati):', e?.message || e); }
      }
      const out = { ok: true, sentTo: dest.split('@')[0] };

      if (mode === 'send_status') {
        let jids, sentSw;
        let skipped = 0, acked = false, delivered = 0, tagDegraded = false, reach = -1;
        try {
          ({ sent: sentSw, jids, reach, skipped, acked, delivered, tagDegraded } = await sendStatusResilient(S, content, {
            extra: tags.extra, force: tags.force, mentionNodes: mentionedUsersNode([...tags.force, ...tags.groups.map((g) => g.id)]),
          }));
        } catch (e) { throw stageErr('kirim SW', e); }

        // Kirim "mention SW" ke tiap grup yang di-tag (best-effort)
        let tagRes = { groupsOk: [], friendsOk: [], fail: [] };
        if (sentSw?.key && (tags.groups.length || tags.friends.length)) tagRes = await sendMentionNotices(S, sentSw.key, tags.groups, tags.friends);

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
            hidden: S.hiddenCount(),
            tagGroups: tags.groups.map((g) => g.name),
            tagFriends: tags.friends.map((e) => e.name),
            createdAt: now,
            expiresAt: now + SW_TTL_MS,
          });
        }

        const warn = [];
        if (tags.friends.length && tagDegraded) warn.push('WhatsApp menolak penanda tag teman, jadi SW tayang tanpa notifikasi tag (nama @ tetap ada di caption).');
        if (reach === 0 && jids.length > 1) warn.push('WhatsApp tidak mengembalikan perangkat satu pun kontak/anggota grup, jadi SW hanya akan terlihat di HP kamu. Cek log server: baris "[SW] penonton terdeteksi".');
        for (const f2 of tagRes.fail) warn.push(`Tag "${f2.name}" gagal: ${f2.why}`);
        if (tags.unreachable) warn.push(`${tags.unreachable} anggota grup tidak terjangkau (akun mereka hanya terbaca LID).`);
        out.status = {
          viewers: jids.length, reachable: reach, hidden: S.hiddenCount(), skipped, acked, delivered,
          tags: { groups: tags.groups.length, friends: tags.friends.length, groupsOk: tagRes.groupsOk.length, friendsOk: tagRes.friendsOk.length, extraViewers: tags.extra.length },
          warn,
        };
      }

      // Upload sukses pertama kali -> tutorial otomatis disembunyikan (tersimpan, bisa ditampilkan lagi lewat tombol)
      if (!S.prefs.uploadedOnce) { S.prefs.uploadedOnce = true; S.prefs.tutHidden = true; S.savePrefs(); }
      res.json(out);
    } catch (e) {
      res.status(400).json({ error: e.message });
    } finally { done(); }
  });
});

app.listen(PORT, () => console.log(`SW HD by Vinz Kazuma jalan di port ${PORT}`));

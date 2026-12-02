// Patch otomatis Baileys sebelum dipakai (jalan sekali tiap bot start, aman dijalankan berulang).
// Alasan: sejak Feb 2026 WhatsApp dilaporkan menolak klien Baileys yang mengaku Platform.WEB
// dengan error 405 "Connection Failure". Patch ini mengubahnya jadi Platform.MACOS.
import fs from 'fs';
import path from 'path';
import { createRequire } from 'module';

function findBaileysDir() {
  const candidates = [path.resolve(process.cwd(), 'node_modules/@whiskeysockets/baileys')];
  try {
    const require = createRequire(import.meta.url);
    candidates.unshift(path.dirname(require.resolve('@whiskeysockets/baileys/package.json')));
  } catch {}
  return candidates.find((d) => fs.existsSync(path.join(d, 'package.json')));
}

function walk(dir, out = []) {
  for (const f of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, f.name);
    if (f.isDirectory()) walk(p, out);
    else if (/\.(c|m)?js$/.test(f.name)) out.push(p);
  }
  return out;
}

try {
  const dir = findBaileysDir();
  if (!dir) {
    console.log('[PATCH] Folder Baileys tidak ditemukan, dilewati.');
  } else {
    const ver = JSON.parse(fs.readFileSync(path.join(dir, 'package.json'), 'utf8')).version;
    let patched = 0;
    let already = 0;
    for (const file of walk(path.join(dir, 'lib'))) {
      const src = fs.readFileSync(file, 'utf8');
      if (/UserAgent\.Platform\.WEB\b/.test(src)) {
        fs.writeFileSync(file, src.replace(/(UserAgent\.Platform\.)WEB\b/g, '$1MACOS'));
        patched++;
      } else if (/UserAgent\.Platform\.MACOS\b/.test(src)) already++;
    }
    console.log(`[PATCH] Baileys ${ver}: ${patched ? `${patched} file dipatch (Platform.WEB -> MACOS)` : already ? 'sudah dipatch' : 'tidak ada yang perlu dipatch'}.`);
  }
} catch (e) {
  console.log('[PATCH] Gagal patch Baileys:', e?.message || e);
}

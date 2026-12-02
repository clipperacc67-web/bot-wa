# SW HD — by Vinz Kazuma

Web upload SW HD (tanpa kompres) dengan login Pairing Code (bisa kode custom 8 karakter).

## Deploy ke Railway
1. Push folder ini ke GitHub, lalu Railway → New Project → Deploy from GitHub.
2. **Variables**: `ADMIN_PASSWORD` (wajib, password panel), `DATA_DIR=/data`, opsional `MAX_UPLOAD_MB=200`.
3. **Volume**: tambah Volume, mount path `/data` (supaya session WA, kontak & privasi tidak hilang saat redeploy).
4. Settings → Networking → Generate Domain. Buka domainnya, masuk pakai ADMIN_PASSWORD.

## Alur
Masuk panel → Pairing code → tunggu kontak terdeteksi (hijau) → atur privasi → pilih mode → upload.

## Lokal
`npm install && ADMIN_PASSWORD=rahasia npm start` → http://localhost:3000

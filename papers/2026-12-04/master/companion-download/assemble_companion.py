from pathlib import Path
import hashlib

root = Path(__file__).resolve().parent
pdf = b''.join((root / f'part-{i:02}.bin').read_bytes() for i in range(7))
if len(pdf) != 4789904:
    raise SystemExit('Companion segments have the wrong total size.')
if hashlib.sha256(pdf).hexdigest() != 'd8ac7ed65568b0a90a03ee46a1b51e9c362f43e25b317305aaf0cd2ff23d39b1':
    raise SystemExit('Companion segments do not match the published SHA-256.')
if hashlib.sha1(b'blob ' + str(len(pdf)).encode() + b'\x00' + pdf).hexdigest() != '57bdf3dddfcb8fa70283686195ee45f216b32c86':
    raise SystemExit('The assembled PDF has a different Git blob identity.')
out = root.parent / 'Canonical_Weil_Companion.pdf'
if out.exists() and out.read_bytes() != pdf:
    raise SystemExit('Refusing to overwrite a different companion edition.')
out.write_bytes(pdf)
print(out)

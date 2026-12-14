#!/usr/bin/env python3
"""Static source and work-package checks only. No mathematical proof checking."""
import hashlib
import json
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parents[1]

def check(ok, message):
    if not ok:
        raise SystemExit(message)

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

r = json.loads((root / 'verification/WORK_PACKAGES.json').read_text())
check(r['status'] == 'SPECIFICATION_ONLY', 'incorrect registry status')
seen = {}
ancestors = {}
for p in r['packages']:
    i = p['id']
    check(i not in seen, 'duplicate package: '+i)
    check(p['status'] == 'OPEN_NATIVE_FORMALIZATION', 'unearned promotion: '+i)
    check(len(set(p['depends_on'])) == len(p['depends_on']), 'duplicate dependency: '+i)
    deps = set(p['depends_on'])
    check(deps <= seen.keys(), 'missing or non-topological dependency: '+i)
    ancestors[i] = deps.union(*(ancestors[d] for d in deps))
    seen[i] = p
counts = dict(Counter(i[0] for i in seen))
check(counts == {'A':18,'P':11,'T':36,'C':4}, 'unexpected package population')
for i in seen:
    if i.startswith(('A','P')):
        check(not any(d.startswith(('T','C')) for d in ancestors[i]), 'cycle into independent support: '+i)
    if i.startswith('T'):
        check(not any(d.startswith('C') for d in ancestors[i]), 'tensor uses terminal: '+i)
for i in ['T29','T30','T31','T32','T33','T34','T35','T36']:
    check(not (ancestors[i] & {'P10','T24','T25','T26','T27','T28'}), 'geometric construction uses prime-excess/upper branch: '+i)
check({'P10','T18','T19','T28','T36'} <= ancestors['C02'], 'terminal misses comparison dependency')
check('A12' in ancestors['C03'] and 'C01' in ancestors['C03'], 'energy terminal incomplete')
check({'A16','A17','C01'} <= ancestors['C04'], 'matrix terminal incomplete')
expected = {
    'sources/ERH.pdf': '95af7eae4661b66b4a4b2e21ca84f96dcb7558a5cde6b7ef7611898bea903ac1',
    'sources/ATG.pdf': '532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68',
    'sources/ACH.pdf': 'aba24566c27884a0f6a8759927da9ba260f192465ff43f74e4b3d2bd9ab4b7d9',
    'proofs/01-Exact-Energy-and-Gram.md': '0a894a2777f0563af2f1de6573acb9cddd6613ac8b8559af7171c04015d5b5e7',
    'proofs/02-Theta-Bridge.md': '43aa86038a37dfbbedca4dd300e9a365454585a55e4c84ec1d6409b10e600eff',
}
for p, h in expected.items():
    check(sha256(root / p) == h, 'source hash mismatch: '+p)
geom = json.loads((root/'sources/Geom/FETCH_RECEIPT.json').read_text())
check(geom['pin'] == r['pins']['external_papers'], 'Geom pin mismatch')
names = set()
for p in geom['files']:
    check(p['name'] not in names, 'duplicate Geom receipt: '+p['name'])
    names.add(p['name'])
    check(p['status']=='saved' and p['exact_git_blob_match'], 'incomplete Geom source receipt')
    b = (root/'sources/Geom'/p['name']).read_bytes()
    check(hashlib.sha256(b).hexdigest()==p['local_sha256'], 'Geom SHA256 mismatch')
    check(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==p['git_blob'], 'Geom Git blob mismatch: '+p['name'])
check(names=={p.name for p in (root/'sources/Geom').iterdir() if p.suffix in {'.tex','.bib'}}, 'Geom inventory mismatch')
print('PASS: 69 proposed open packages; topological order; independent support and lower-branch separation')
print(f'PASS: {len(expected)} original SHA-256 matches; {len(names)} Geom source Git-blob and SHA-256 matches')
print('SPECIFICATION_ONLY: no Lean build, proof validation, or theorem admission performed.')

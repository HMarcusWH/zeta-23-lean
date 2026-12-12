#!/usr/bin/env python3
"""Install reviewed isolated follow-up files after the independent fixture commit."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

root = Path('/workspace/scratch/a579a155ea87')
repo = root / 'zeta-23-lean'
def git(*args):
    return subprocess.check_output(['git', '-C', str(repo), *args]).decode().strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
old = '95ce9fd77b902fa0ad53393f87acb36ee4a7547c'
freeze = 'f479810e046e0714289dca06d559a50691aa37c3'
if git('rev-parse', 'HEAD') != old or git('status', '--porcelain', '--untracked-files=all'):
    raise RuntimeError('expected clean exact pre-install head')
preserve = [
 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean',
 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean',
 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualMapRank.lean',
]
preserve += [p for p in git('ls-files').splitlines() if p.endswith('/M43FrameSelection.lean')
             or p.endswith('/SourceMatch.lean') or p.endswith('/ComparisonFormsOfRowPos.lean')]
before = {p: {'blob': git('rev-parse', old + ':' + p), 'sha256': sha(repo / p)} for p in preserve}
git('merge', '--ff-only', freeze)
prefix = 'verification/step4-pr333/r3-s3-followup-20261210/'
pairs = [(root / 'followup-rank/physical-draft/M47ActualPhysicalMapRank.lean',
          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualPhysicalMapRank.lean')]
for source, names in [
 ('followup-rank/physical-draft', ['RankPhysicalRoots.json', 'actual7_qualify.py', 'test_actual7_qualify.py']),
 ('followup-chain/origin87-draft', ['origin87_qualify.py', 'test_origin87_qualify.py']),
 ('followup-chain/kernel-adapter-draft', ['kernel_qualify.py', 'test_kernel_qualify.py']),
]:
    pairs += [(root / source / name, prefix + name) for name in names]
for source, relative in pairs:
    target = repo / relative
    if target.exists():
        raise RuntimeError('new path already exists: ' + relative)
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
readme = repo / prefix / 'README.md'
with readme.open('a') as stream:
    stream.write('''\n## Actual projected-map and physical-lift qualification\n\n`actual7_qualify.py` is a separate proposed seven-root scope. It checks the three unchanged actual projected-map candidates and four physical-lift candidates against separately frozen literal fixtures. The original projected-map fixture remains fixed at `e7d644a733554b784d97940821125b3f6a0f6efb`; the physical fixture was independently committed at `f479810e046e0714289dca06d559a50691aa37c3` before its candidate existed. `RankPhysicalRoots.json` preserves their proposed status and exact required-input/exclusion cuts.\n\nStock requires an already verified same-head direct4 stage. It authenticates all reused project objects, compiles both independent fixtures before either candidate module, then runs the unchanged rigid comparison and controls for all seven roots. It does not rewrite a frozen registry. The physical conclusions retain the caller's positive rational scale and every original twist. The matrix conclusion is for fixed bases of the original ramified source and the actual theta-one range. Nonzero complex rank or a matrix entry does not certify a nonintegral valuation quotient, an affordable selected-family index, or strict independent M48 normalization.\n\n## All 87 actual compiler origins\n\n`origin87_qualify.py run` requires real direct4 stock and closure receipts. It compiles only the two additional bound-origin modules missing from the direct cone and asks the pinned compiler for the exact origin of every one of the 87 bound declarations, including definitions. The exact ordered population, live and retained extra objects, command records, source bytes and donor receipts are verified before and after the census. The two conditional modules receive metadata coverage only. Use `verify` to recheck the complete receipt.\n\n## Fresh and alternate kernels\n\n`kernel_qualify.py` accepts only `s3-original-direct4` and `s3-actual-physical7`. Its `fresh`, `alternate`, `verify-fresh` and `verify-alternate` phases require authentic stock and closure evidence for that exact scope and source. The alternate phase retains the unchanged mandatory sandbox preflight, all original primitive exports, both Nanoda and stock-kernel acceptance, and the real forbidden-axiom negative control. The registered generic M47 scope continues to use unchanged R2 qualification. Cached dependency authentication does not establish an independent source rebuild. Successful individual receipts make no automatic scientific admission or original-unit discharge.\n''')
paths = [relative for _, relative in pairs] + [prefix + 'README.md']
git('add', '--', *paths)
git('commit', '-m', 'Add fixture-bound actual physical transport and narrow execution gates [skip ci]')
head = git('rev-parse', 'HEAD')
after = {p: {'blob': git('rev-parse', head + ':' + p), 'sha256': sha(repo / p)} for p in preserve}
if before != after or git('status', '--porcelain', '--untracked-files=all'):
    raise RuntimeError('preserved sources or clean checkout changed')
record = {'head': head, 'tree': git('rev-parse', 'HEAD^{tree}'), 'fixture_parent': freeze,
          'previous_live_head': old, 'preserved_sources': after,
          'new_files': {p: {'sha256': sha(repo / p), 'bytes': (repo / p).stat().st_size} for p in paths},
          'proof_qualification': False, 'remote_mutation': False}
out = root / 'followup-evidence/final-source-install.json'
with out.open('x') as stream:
    json.dump(record, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'head': head, 'tree': record['tree'], 'preserved_sources': len(after), 'new_files': len(paths)}))

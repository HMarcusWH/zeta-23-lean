#!/usr/bin/env python3
"""Read-only census of existing Lean objects. No builds or borrowed-path writes."""
from collections import Counter, defaultdict
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

OUT = Path('/workspace/scratch/a579a155ea87/followup-chain')
roots = ['/workspace/scratch', '/tmp']
args = ['rg', '--files', '--hidden', '-g', '*.olean*', '-g', '!**/.git/**', *roots]
result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
if result.returncode not in (0, 1):
    raise RuntimeError(result.stderr)
files = sorted(set(result.stdout.splitlines()))

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for b in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()

def stat(path, digest=False):
    p = Path(path)
    s = p.stat()
    record = {'path': str(p), 'bytes': s.st_size, 'mtime_ns': s.st_mtime_ns,
              'device': s.st_dev, 'inode': s.st_ino, 'resolved_path': str(p.resolve())}
    if digest:
        record['sha256'] = sha(p)
    return record

def family(path):
    for prefix in ('Zeta23Arithmetic', 'Zeta23', 'Zeta23WindowArithmetic', 'Mathlib', 'Lean', 'Init', 'Std', 'Lake'):
        if '/' + prefix + '/' in path or Path(path).name.split('.olean')[0] == prefix:
            return prefix
    return 'other'

groups = defaultdict(list)
for path in files:
    p = Path(path)
    parts = p.parts
    if '.lake' in parts and 'build' in parts and 'lib' in parts:
        i = max(i for i, n in enumerate(parts) if n == 'lean') if 'lean' in parts else len(parts) - 1
        key = str(Path(*parts[:i + 1]))
    elif '/lib/lean/' in path:
        key = path.split('/lib/lean/')[0] + '/lib/lean'
    elif '/objects/' in path:
        key = path.split('/objects/')[0] + '/objects'
    else:
        key = str(p.parent)
    groups[key].append(path)

actual = [p for p in files if family(p) in ('Zeta23Arithmetic', 'Zeta23WindowArithmetic')]
mathlib_umbrella = [p for p in files if Path(p).name.startswith('Mathlib.olean')]
generic_rank = [p for p in files if any(s in p for s in ('M47FrameRank', 'M42FrameCharge', 'M47KernelRank', 'R2Expected/F005'))]
native_step4 = [p for p in files if '/Zeta23/Step4Compression/' in p]
summaries = [{'object_root': key, 'files': len(value), 'families': dict(sorted(Counter(family(p) for p in value).items()))} for key, value in sorted(groups.items())]

report = {
    'schema': 'R3_S3_EXISTING_OBJECT_METADATA_CENSUS_V1',
    'observed_at_utc': datetime.now(timezone.utc).isoformat(),
    'search_roots': roots, 'argv': args, 'exit_code': result.returncode,
    'stderr': result.stderr, 'total_object_files': len(files),
    'classification': 'METADATA_AND_SELECTED_HASHES_ONLY; no compiler validity or provenance acceptance',
    'symlink_limit': 'rg follows no directory symlinks by default; object paths within linked trees may be represented only by their real source root if in the scanned roots',
    'roots': summaries,
    'actual_arithmetic_objects': [stat(p, True) for p in actual],
    'mathlib_umbrella_objects': [stat(p, True) for p in mathlib_umbrella],
    'generic_frame_rank_objects': [stat(p, True) for p in generic_rank],
    'native_step4_objects': [stat(p, True) for p in native_step4],
    'builds_run': 0, 'borrowed_paths_changed': False,
}
OUT.mkdir(exist_ok=True)
(OUT / 'available_objects.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
(OUT / 'available_object_paths.txt').write_text('\n'.join(files) + '\n')
print(json.dumps({k: report[k] for k in ('observed_at_utc', 'total_object_files', 'roots', 'actual_arithmetic_objects', 'mathlib_umbrella_objects', 'generic_frame_rank_objects')}, indent=2))

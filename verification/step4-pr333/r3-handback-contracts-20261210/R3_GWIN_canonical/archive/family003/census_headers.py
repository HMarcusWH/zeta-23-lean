"""Read-only source-header and object-presence census; never a proof graph."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import shutil

OUT = Path('/workspace/scratch/db99f545cc66/work/family003')
STAGE = Path('/tmp/r3-gwin-family-source/.family003')
MATHLIB = Path('/workspace/scratch/ea6e8b13419d/mathlib')

def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif not depth and text[i:i+2] == '--':
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            if not depth or text[i] == '\n':
                out.append(text[i])
            i += 1
    return ''.join(out)

def imports(path):
    text = strip_comments(path.read_text())
    result = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line == 'module' or line == 'prelude':
            continue
        found = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
        if not found:
            break
        result.extend(name for name in found[1].split() if name != 'all')
    return result

def closure(seeds):
    todo, found, missing_source = list(seeds), set(), []
    while todo:
        module = todo.pop()
        if module in found:
            continue
        found.add(module)
        path = MATHLIB / (module.replace('.', '/') + '.lean')
        if not path.is_file():
            missing_source.append(module)
            continue
        todo.extend(name for name in imports(path) if name == 'Mathlib' or name.startswith('Mathlib.'))
    absent = [name for name in sorted(found)
              if not (MATHLIB / '.lake/build/lib/lean' / (name.replace('.', '/') + '.olean')).is_file()]
    return {'mathlib_source_header_modules': len(found),
            'missing_sources': sorted(missing_source),
            'missing_olean_count': len(absent), 'missing_oleans': absent}

record = json.loads((OUT / 'source-rehearsal/upstream.json').read_text())
roots = {'OAI': STAGE / 'upstream/lean', 'PrimeNumberTheoremAnd': STAGE / 'PrimeNumberTheoremAnd',
         'RellichKondrachov': STAGE / 'rellich-kondrachov'}
direct = set()
for name in record['source_modules']:
    path = roots[name.split('.')[0]] / (name.replace('.', '/') + '.lean')
    direct.update(module for module in imports(path) if module == 'Mathlib' or module.startswith('Mathlib.'))
result = {'timestamp_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'status': 'SOURCE_HEADER_OBJECT_PRESENCE_ONLY',
          'method': 'Nested comment stripping; initial module/import header only; no proof edges.',
          'mathlib_path': str(MATHLIB), 'mathlib_revision': '56a005855ea17e0b0958f73ec801ae140b0a1679',
          'upstream_receipt_sha256': hashlib.sha256((OUT / 'source-rehearsal/upstream.json').read_bytes()).hexdigest(),
          'external_direct_mathlib_imports': len(direct),
          'external': closure(direct),
          'gauss_sum': closure(['Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum']),
          'workspace_disk_bytes': dict(zip(['total', 'used', 'free'], shutil.disk_usage('/workspace'))),
          'tmpfs_disk_bytes': dict(zip(['total', 'used', 'free'], shutil.disk_usage('/tmp'))),
          'proof_closure': False, 'proof_acceptance': False}
(OUT / 'header-cache-census.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({key: value if key not in ('external', 'gauss_sum') else {k: v for k,v in value.items() if k != 'missing_oleans'} for key,value in result.items()}, indent=2))

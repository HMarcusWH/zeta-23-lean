"""Check the archived compilation records against this checkout. This does not run Lean."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
from build import check


def main():
    lock, patches, modules, _ = build.validate_sources()
    folder = build.HERE / 'verification'
    results = json.loads((folder / 'result.json').read_bytes())
    check(results['lock'] == lock['digest'], 'different source lock')
    check(lock['lean_commit'] in results['toolchain'], 'unexpected Lean version')
    archive = folder / 'modules.json.gz'
    check(build.sha(archive) == results['artifacts_sha256'], 'archive changed')
    records = json.loads(gzip.decompress(archive.read_bytes()))
    check(set(records) == set(modules) and len(records) == results['modules'], 'module inventory')
    for m, record in records.items():
        raw = build.source(m).read_bytes().decode('utf-8')
        text = build.apply_port(m, raw, patches)
        digest = hashlib.sha256(text.encode('utf-8')).hexdigest()
        check(digest == record['lean'], 'compiled source mismatch for ' + m)
        check(record['exit'] == 0, 'nonzero compiler exit for ' + m)
        check('.olean' in record['objects'] and
              all(re.fullmatch('[a-f0-9]{64}', v) for v in record['objects'].values()),
              'missing object digest for ' + m)
        check(not re.search(r'error[:(]|sorryAx|declaration uses .sorry', record['log']),
              'compiler diagnostic for ' + m)
    check(set(results['roots']) == set(build.ROOTS.values()), 'root inventory')
    for task, m in build.ROOTS.items():
        ns = ('Zeta23.Step4Compression.Native.S5.Moments.' if task == 'moments'
              else 'Zeta23.S5Transfer.')
        expected = [ns + k for k in build.REPORTS[task]]
        table = build.print_axioms(records[m]['log'], expected)
        check(table == records[m]['axioms'] == results['roots'][m], 'reports differ for ' + m)
        print(m, len(table), 'axiom reports')
    print('PASS archived records only. Use build.py full for a fresh compilation.')


if __name__ == '__main__':
    main()

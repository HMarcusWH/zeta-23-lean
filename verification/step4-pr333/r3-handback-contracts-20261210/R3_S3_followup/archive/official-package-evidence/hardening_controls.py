#!/usr/bin/env python3
"""Exercise only the three concrete provenance boundaries; no network or Lean."""
import asyncio
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
base = Path(__file__).parent
spec = importlib.util.spec_from_file_location('official_view', base / 'prepare_official_view.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
results = []


def rejection(name, operation, expected):
    try:
        operation()
    except RuntimeError as error:
        if expected not in str(error):
            raise RuntimeError('wrong rejection for ' + name + ': ' + str(error))
        results.append({'control': name, 'status': 'REJECTED_AS_REQUIRED', 'reason': str(error)})
    else:
        raise RuntimeError('invalid provenance was accepted: ' + name)


plan = m.verify_plan()
results.append({'control': 'unmodified_frozen_plan', 'status': 'ACCEPTED'})
archives = m.lines(base / 'reused-archives.expected.jsonl') + m.lines(base / 'additional-acquisition.jsonl')
m.authenticate_archive_bindings(archives)
results.append({'control': 'all_9031_original_archive_keys_and_bytes', 'status': 'ACCEPTED'})
changed = copy.deepcopy(archives)
changed[0]['archive'] = '0000000000000000.ltar'
rejection('same_module_other_archive_key', lambda: m.authenticate_archive_bindings(changed),
          'archive key differs from frozen census')

with tempfile.TemporaryDirectory(prefix='control-', dir=base) as directory:
    temporary = Path(directory)
    test_plan = copy.deepcopy(plan)
    for row in test_plan['derived_controls']:
        dest = temporary / Path(row['path']).name
        shutil.copyfile(row['path'], dest)
        row.update(m.identity(dest))
    m.write(temporary / 'plan.json', test_plan)
    m.EVIDENCE = temporary
    m.verify_plan()
    target = temporary / 'module-census.input.jsonl'
    rows = m.lines(target)
    rows[0]['archive'] = '0000000000000000.ltar'
    m.write_lines(target, rows)
    rejection('mutated_derived_module_census', m.verify_plan, 'input receipt changed:')
    m.EVIDENCE = base

rejection('unrecorded_preexisting_download_directory',
          lambda: asyncio.run(m.acquire_async()), 'fresh acquisition requires an absent cache directory')
report = {'status': 'PROVENANCE_CONTROLS_PASS', 'python_optimization': sys.flags.optimize,
          'valid_controls': 2, 'negative_controls': 3, 'results': results,
          'network_requests': 0, 'lean_processes': 0, 'source_changes': False}
output = base / ('hardening-controls-optimized.json' if sys.flags.optimize else 'hardening-controls-normal.json')
m.write(output, report)
print(json.dumps(report), flush=True)

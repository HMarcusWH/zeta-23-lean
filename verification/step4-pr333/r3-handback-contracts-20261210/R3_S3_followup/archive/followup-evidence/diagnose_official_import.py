#!/usr/bin/env python3
"""Bounded import measurement for the new authenticated official package view."""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

root = Path('/workspace/scratch/a579a155ea87')
checkpoint = Path('/workspace/library-files/r3-s3-followup-work-a579a155ea87')
stage = checkpoint / 'source-stage-direct'
runtime = Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux')
out = root / 'followup-evidence/diagnostic-official-full-import'
out.mkdir(exist_ok=False)
source = out / 'OfficialMathlibImport.lean'
source.write_text('import Mathlib\n#check Nat.add\n')
env = dict(os.environ)
env['PATH'] = str(runtime / 'bin') + ':' + env['PATH']
env.pop('LEAN_PATH', None)
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=stage, env=env, text=True).strip()
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_ABORT_ON_PANIC'] = '1'
env['LAKE_ARTIFACT_CACHE'] = 'false'
paths = env['LEAN_PATH'].split(':')
if any('private-packages-official' not in p and p != str(stage / '.lake/build/lib/lean') and p != str(runtime / 'lib/lean') for p in paths):
    raise RuntimeError('unexpected package search view')
argv = [str(runtime / 'bin/lean'), '-j1', '--tstack=400000', '-DmaxHeartbeats=4000000', '--profile', '--root=' + str(out), str(source)]
def memory():
    fields = dict(line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
    return {k: fields[k].strip() for k in ['MemAvailable', 'MemTotal', 'Shmem', 'SwapFree']}
def digest(p):
    with p.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
samples, reason = [], None
start = time.monotonic()
with (out / 'compiler.log').open('xb') as log:
    proc = subprocess.Popen(argv, cwd=stage, env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    while proc.poll() is None:
        elapsed = time.monotonic() - start
        mem = memory()
        row = {'seconds': elapsed, 'memory': mem}
        try:
            status = dict(line.split(':', 1) for line in Path(f'/proc/{proc.pid}/status').read_text().splitlines() if ':' in line)
            tail = Path(f'/proc/{proc.pid}/stat').read_text().split(') ', 1)[1].split()
            row['process'] = {k: status.get(k, '').strip() for k in ['VmRSS', 'VmHWM', 'RssAnon', 'RssFile', 'Threads', 'State']}
            row.update(major_faults=int(tail[9]), user_ticks=int(tail[11]), system_ticks=int(tail[12]))
        except FileNotFoundError:
            pass
        samples.append(row)
        if len(samples) % 30 == 1:
            print(json.dumps(row), flush=True)
        if elapsed > 240:
            reason = 'DIAGNOSTIC_WALL_LIMIT_240_SECONDS'
        if int(mem['MemAvailable'].split()[0]) < 262144:
            reason = 'HOST_AVAILABLE_MEMORY_BELOW_256_MIB'
        if reason:
            os.killpg(proc.pid, signal.SIGTERM)
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            break
        time.sleep(1)
code = proc.wait()
record = {'status': 'DIAGNOSTIC_ONLY', 'head': subprocess.check_output(['git', '-C', str(root / 'zeta-23-lean'), 'rev-parse', 'HEAD'], text=True).strip(),
          'argv': argv, 'cwd': str(stage), 'LEAN_PATH': env['LEAN_PATH'], 'exit_code': code,
          'controlled_stop': reason, 'seconds': time.monotonic() - start, 'samples': samples,
          'source_sha256': digest(source), 'log_sha256': digest(out / 'compiler.log'),
          'official_cache_receipt_sha256': digest(checkpoint / 'official-package-evidence/receipt.json'),
          'package_roots_receipt_sha256': digest(checkpoint / 'private-packages-official/PrivatePackageRoots.json'),
          'qualification': False, 'independent_dependency_rebuild': False}
(out / 'receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: record[k] for k in ['exit_code', 'seconds', 'controlled_stop']}), flush=True)
print((out / 'compiler.log').read_text(errors='replace')[-5000:], flush=True)
raise SystemExit(code if code >= 0 else 1)

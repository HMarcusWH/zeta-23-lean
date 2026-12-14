from pathlib import Path
import argparse, hashlib, json, os, resource, subprocess, time

p = argparse.ArgumentParser()
p.add_argument('source_root', type=Path)
p.add_argument('source', type=Path)
p.add_argument('label')
p.add_argument('--memory', type=int, default=3072)
p.add_argument('--mathlib', action='store_true')
p.add_argument('--timeout', type=int, default=180)
a = p.parse_args()
root = Path('/workspace/scratch/cc4fc96d5454')
evidence = root / 'work/followup/verification'
objects = Path('/tmp/r3-s2-followup-cc4f/objects')
lean = Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux/bin/lean')
src = a.source_root / a.source
obj = (objects / a.source).with_suffix('.olean')
obj.parent.mkdir(parents=True, exist_ok=True)
log = evidence / (a.label + '.log')
sha = lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
before = sha(src)
snapshot = evidence / 'source-snapshots' / (a.label + '.lean')
snapshot.parent.mkdir(parents=True, exist_ok=True)
snapshot.write_bytes(src.read_bytes())
argv = [str(lean), '-j1', '-M' + str(a.memory), '--root=' + str(a.source_root),
        '-o', str(obj), '-i', str(obj.with_suffix('.ilean'))]
if a.mathlib:
    argv += ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
             '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false']
argv += [str(src)]
env = os.environ.copy()
env['LEAN_PATH'] = str(objects)
env['LEAN_NUM_THREADS'] = '1'
started = time.time()
with log.open('w') as stream:
    try:
        code = subprocess.run(argv, cwd=a.source_root, env=env, stdout=stream,
                              stderr=subprocess.STDOUT, timeout=a.timeout).returncode
    except subprocess.TimeoutExpired:
        code = 'TIMEOUT_' + str(a.timeout) + 'S'
result = dict(argv=argv, cwd=str(a.source_root), LEAN_PATH=str(objects),
              timestamp_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
              source_sha256_before=before, source_sha256_after=sha(src),
              source_snapshot=str(snapshot),
              exit_code=code, elapsed_seconds=time.time() - started,
              log=str(log), log_sha256=sha(log),
              object_sha256=sha(obj) if code == 0 and obj.is_file() else None,
              source_head=subprocess.check_output(['git', 'rev-parse', 'HEAD'],
                  cwd=root / 'repo', text=True).strip(),
              scope='NARROW_COMPILE_ONLY_NOT_FULL_QUALIFICATION')
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
result['child_resources'] = dict(user_cpu_seconds=usage.ru_utime,
    system_cpu_seconds=usage.ru_stime, maximum_resident_kib=usage.ru_maxrss,
    major_page_faults=usage.ru_majflt, minor_page_faults=usage.ru_minflt)
(evidence / (a.label + '.json')).write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
print(log.read_text()[-16000:], flush=True)
raise SystemExit(0 if code == 0 else 1)

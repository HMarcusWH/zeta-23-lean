"""Narrow diagnostic execution; central compact-stage and admission gates remain separate."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time
from types import SimpleNamespace

BASE = Path('/workspace/scratch/41fc0cb52f46')
STAGE = BASE / 'work/primepowers-repeat/source'
OBJECTS = BASE / 'work/primepowers-repeat/objects'
CACHE = Path('/tmp/pr333-r3-gwin-mathlib')
RUNTIME = Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux')

tag, module = sys.argv[1:3]
out = BASE / 'evidence/primepowers' / tag
out.mkdir(parents=True, exist_ok=False)
source = STAGE / (module.replace('.', '/') + '.lean')
obj = OBJECTS / (module.replace('.', '/') + '.olean')
obj.parent.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
paths = [OBJECTS, CACHE / '.lake/build/lib/lean']
paths += sorted((CACHE / '.lake/packages').glob('*/.lake/build/lib/lean'))
env['LEAN_PATH'] = ':'.join(str(p) for p in paths)
env['LEAN_NUM_THREADS'] = '1'
env['PATH'] = str(RUNTIME / 'bin') + ':' + env.get('PATH', '')
argv = [str(RUNTIME / 'bin/lean'), '-j1', '-M4608', '--root=' + str(STAGE),
        '-o', str(obj), '-i', str(obj.with_suffix('.ilean')), str(source)]
if module.startswith('ExportClosure'):
    argv.insert(2, '--tstack=400000')
before = source.read_bytes()
(out / 'source.lean').write_bytes(before)
start = time.monotonic()
with (out / 'compiler.log').open('wb') as stream:
    try:
        result = subprocess.run(argv, cwd=STAGE, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=120)
    except subprocess.TimeoutExpired:
        stream.write(b"R3_EXECUTION_TIMEOUT: 120 seconds; target not accepted\n")
        result = SimpleNamespace(returncode=124)
receipt = {'module':module,'argv':argv,'cwd':str(STAGE),'exit':result.returncode,
           'seconds':time.monotonic()-start,'maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
           'source_sha256':hashlib.sha256(before).hexdigest(),
           'log_sha256':hashlib.sha256((out/'compiler.log').read_bytes()).hexdigest(),
           'LEAN_PATH':env['LEAN_PATH'],'source_unchanged':source.read_bytes()==before,
           'central_compact_stage_qualified':False,'independent_dependency_rebuild':False,
           'proof_acceptance':False,'independent_supplier_admitted':False}
(out/'command.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2),flush=True)
print((out/'compiler.log').read_text(),flush=True)
sys.exit(result.returncode)

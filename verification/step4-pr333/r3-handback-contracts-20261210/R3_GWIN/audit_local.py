"""Narrow source/tree/cache audit; no proof acceptance or cache mutation."""
from pathlib import Path
import hashlib, importlib.util, io, json, os, re, subprocess, sys, tarfile, time

REPO = Path('/workspace/scratch/41fc0cb52f46/repo')
OUT = REPO.parent / 'evidence/family003'
STAGE = Path('/tmp/r3-gwin-family003-source')
BASE = '9f62bf89b4e86adcdfea155c2322859bed000bdd'
COMPAT = REPO / 'verification/step4-pr333/integration-20261209/analytic/compatibility'
sys.path.insert(0, str(REPO / 'verification/step4-pr333'))
import qualify_family003 as family

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod

def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(f'blob {len(b)}\0'.encode() + b).hexdigest()
def git(p, *args): return subprocess.check_output(['git', '-C', str(p), *args])
def save(name, value): (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

record = json.loads((OUT / 'source-rehearsal/upstream.json').read_text())
libraries = {'OAI': STAGE / '.family003/upstream/lean', 'PrimeNumberTheoremAnd': STAGE / '.family003/PrimeNumberTheoremAnd', 'RellichKondrachov': STAGE / '.family003/rellich-kondrachov'}
family.verify_upstream_sources(libraries, record)
frozen = git(REPO, 'show', BASE + ':verification/step4-pr333/gwin-review-20261209/family003-upstream.json')
assert frozen == (OUT / 'source-rehearsal/upstream.json').read_bytes()

rellich = load('r3_rellich_compatibility', COMPAT / 'rellich.py')
_, rm = rellich.manifest()
original = libraries['RellichKondrachov']
rellich.original(original, record, rm)
effective = STAGE / '.family003/rellich-lean435-source-audit'
effective.mkdir()
with tarfile.open(fileobj=io.BytesIO(git(original, 'archive', rellich.BEFORE_TREE))) as tar:
    for member in tar:
        path = Path(member.name)
        assert not path.is_absolute() and '..' not in path.parts
        if member.isdir(): continue
        assert member.isfile()
        dest = effective / path; dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(tar.extractfile(member).read()); dest.chmod(member.mode)
subprocess.run(['git', 'init', '-q', str(effective)], check=True)
subprocess.run(['git', '-C', str(effective), 'add', '.'], check=True)
assert git(effective, 'write-tree').decode().strip() == rellich.BEFORE_TREE
pre = (effective / rellich.SOURCE).read_bytes()
post = rellich.transform(pre, rm)
(effective / rellich.SOURCE).write_bytes(post)
subprocess.run(['git', '-C', str(effective), 'add', rellich.SOURCE], check=True)
assert git(effective, 'write-tree').decode().strip() == rellich.AFTER_TREE
rellich.original(original, record, rm)
save('rellich-tree-authentication.json', {'status':'PASS_SOURCE_TREES_ONLY', 'base':BASE, 'original_revision':rellich.REVISION, 'original_patched_tree':rellich.BEFORE_TREE, 'effective_tree':rellich.AFTER_TREE, 'preimage_blob':blob(pre), 'postimage_blob':blob(post), 'preimage_sha256':sha(pre), 'postimage_sha256':sha(post), 'original_upstream_receipt_unchanged': True, 'proof_acceptance':False, 'target_proofs_checked':0})

count = load('r3_count_compatibility', COMPAT / 'apply.py')
_, cm = count.manifest_bytes()
pre = git(REPO, 'show', BASE + ':' + count.PATH)
post = count.transform(pre, cm)
snap = OUT / 'source-snapshots'; snap.mkdir(exist_ok=True)
(snap / 'CountByIntegralChi-before.lean').write_bytes(pre)
(snap / 'CountByIntegralChi-after.lean').write_bytes(post)
save('count-overlay-authentication.json', {'status':'PASS_AUTHENTICATED_TRANSFORM_ONLY', 'base':BASE, 'preimage_blob':blob(pre), 'postimage_blob':blob(post), 'preimage_sha256':sha(pre), 'postimage_sha256':sha(post), 'full_receiver_stage_prepared':False, 'proof_acceptance':False, 'target_proofs_checked':0})

for name in ['Nonvanishing', 'Arithmetic/EisensteinCoordinates']:
    source = libraries['OAI'] / ('OAI/NumberTheory/DirichletL/' + name + '.lean')
    (snap / (name.replace('/', '_') + '.lean')).write_bytes(source.read_bytes())
source = libraries['OAI'] / 'OAI/NumberTheory/DirichletL/Arithmetic/EisensteinCoordinates.lean'
runtime = Path('/workspace/scratch/bbe00478735e/runtime/lean-4.35.0-linux')
mathlib = Path('/workspace/scratch/c6fe3a37a4fc/qualification/mathlib')
leanpaths = [mathlib / '.lake/build/lib/lean'] + sorted((mathlib / '.lake/packages').glob('*/.lake/build/lib/lean'))
env=os.environ.copy(); env['LEAN_PATH']=':'.join(str(p) for p in leanpaths)
cmd=[str(runtime/'bin/lean'), '-j1', '-DautoImplicit=false', '--root='+str(libraries['OAI']), '-o', str(STAGE/'EisensteinCoordinates.olean'), str(source)]
t0=time.time(); result=subprocess.run(cmd,cwd=STAGE,env=env,capture_output=True,text=True)
(OUT/'dependency-probe.log').write_text(result.stdout+result.stderr)
save('dependency-probe.json', {'argv':cmd,'cwd':str(STAGE),'lean_path':[str(p) for p in leanpaths], 'exit_code':result.returncode,'elapsed_s':time.time()-t0,'source_sha256':sha(source.read_bytes()),'source_git_blob':blob(source.read_bytes()),'lean_sha256':sha((runtime/'bin/lean').read_bytes()),'lean_version':subprocess.check_output([str(runtime/'bin/lean'),'--version'],text=True).strip(),'object_produced':(STAGE/'EisensteinCoordinates.olean').exists(),'status':'BLOCKED_DEPENDENCY_IMPORT' if result.returncode else 'DIAGNOSTIC_COMPILED_ONLY','target_proofs_checked':0,'proof_acceptance':False})
print(result.stdout+result.stderr)
print('Rellich trees and CountByIntegralChi transformation authenticated; no target proofs checked.')

"""Extract exact pinned cache archives, authenticating reused disk bytes.

Only this worker's /tmp trees are written. Identical read-only disk objects may
be linked after byte hashes agree with freshly extracted cache archive bytes.
This is cache authentication, never an independent source rebuild.
"""
from pathlib import Path
import os, json, hashlib, subprocess, shutil, time

ROOT=Path('/workspace/scratch/db99f545cc66/work')
CACHE=Path('/tmp/r3-gwin-cache')
DEP=Path('/tmp/r3-gwin-deps')
ONE=Path('/tmp/r3-gwin-extract-one')
PEER=Path('/workspace/scratch/ea6e8b13419d/mathlib')
LEANTAR='/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux/bin/leantar'

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

DEP.mkdir(exist_ok=True)
rows=[]; archives=[]; start=time.monotonic()
with (ROOT/'evidence/cache-extract-recovery.log').open('w') as log:
    for i,archive in enumerate(sorted(CACHE.glob('*.ltar'))):
        if ONE.exists():shutil.rmtree(ONE)
        ONE.mkdir()
        r=subprocess.run([LEANTAR,'--jobs','1','-x',str(archive)],cwd=ONE,stdout=log,stderr=subprocess.STDOUT)
        if r.returncode:raise RuntimeError('leantar failed '+str(archive))
        archives.append({'name':archive.name,'bytes':archive.stat().st_size,'sha256':sha(archive)})
        for p in ONE.rglob('*'):
            if not p.is_file():continue
            rel=p.relative_to(ONE)
            if '..' in rel.parts:raise RuntimeError('invalid archive path')
            # C and native objects are not loaded by Lean elaboration.
            keep=('lib/lean/' in rel.as_posix() or p.name.endswith('.trace'))
            if not keep:continue
            target=DEP/rel;target.parent.mkdir(parents=True,exist_ok=True)
            digest=sha(p);peer=PEER/rel
            if target.exists() or target.is_symlink():
                if sha(target)!=digest:raise RuntimeError('overlapping cache archive differs')
                p.unlink();continue
            reusable=peer.is_file() and peer.stat().st_size==p.stat().st_size and sha(peer)==digest
            if reusable:
                target.symlink_to(peer)
            else:
                shutil.move(str(p),target)
            rows.append({'path':rel.as_posix(),'bytes':target.stat().st_size,'sha256':digest,
                         'storage':'authenticated-peer-symlink' if reusable else 'owned-cache-object',
                         'target':str(peer) if reusable else None,'archive':archive.name})
        if i%100==0:print('archives',i+1,'files',len(rows),flush=True)
if ONE.exists():shutil.rmtree(ONE)
(ROOT/'evidence/cache-archives-recovery.json').write_text(json.dumps(archives,indent=2)+'\n')
(ROOT/'evidence/cache-object-bindings.json').write_text(json.dumps(rows,indent=2)+'\n')
receipt={'archive_count':len(archives),'object_count':len(rows),'reused_objects':sum(r['storage']=='authenticated-peer-symlink' for r in rows),
 'owned_bytes':sum(r['bytes'] for r in rows if r['storage']=='owned-cache-object'),
 'seconds':time.monotonic()-start,'status':'PINNED_CACHE_ACQUIRED_AND_BYTE_AUTHENTICATED',
 'independent_source_rebuild':False,'proof_acceptance':False}
(ROOT/'evidence/cache-extract-recovery.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)

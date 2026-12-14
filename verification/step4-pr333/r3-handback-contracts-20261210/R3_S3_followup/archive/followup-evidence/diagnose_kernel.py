#!/usr/bin/env python3
"""Monitored, bounded diagnosis; this emits no qualification claim."""
import argparse,hashlib,json,os,pathlib,shutil,signal,subprocess,time
p=argparse.ArgumentParser();p.add_argument('phase',choices=['import','m47','full']);p.add_argument('--heartbeats',type=int,default=100000);p.add_argument('--tag',default='');p.add_argument('--memory',type=int,default=3000);a=p.parse_args()
root=pathlib.Path('/workspace/scratch/a579a155ea87');repo=root/'zeta-23-lean'
work=pathlib.Path('/home/agent/r3-s3-followup/kernel-diagnostic');src=work/'source';obj=work/'objects'
src.mkdir(parents=True,exist_ok=True);obj.mkdir(exist_ok=True)
rt=pathlib.Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux')
mathlib=pathlib.Path('/workspace/scratch/ea6e8b13419d/mathlib')
pkgs=[x['name'] for x in json.loads((mathlib/'lake-manifest.json').read_text())['packages']]
paths=[obj]
for d in [pathlib.Path('/home/agent/r3-s3-followup/deps'),pathlib.Path('/tmp/r3-gwin-deps'),pathlib.Path('/tmp/pr333-r3-gwin-mathlib')]:
    paths += [d/'.lake/build/lib/lean',*(d/'.lake/packages'/x/'.lake/build/lib/lean' for x in pkgs)]
paths.append(rt/'lib/lean')
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
stem=pathlib.Path('Zeta23Arithmetic/Research/Step4Compression/Continuation')
m42=root/'evidence/kernel-baseline/objects'/stem/'M42FrameCharge.olean'
if sha(m42)!='461a4d144219aabac53f12b6bcbb41b72ea3eaf4f50fda43c9586e27844d19df':raise RuntimeError('M42 object differs')
(obj/stem).mkdir(parents=True,exist_ok=True);shutil.copy2(m42,obj/stem/'M42FrameCharge.olean')
if a.phase=='full':
    module='ImportFullMathlib';source=src/(module+'.lean')
    source.write_text('import Mathlib\n#check Nat.add\n')
elif a.phase=='import':
    module='ImportM42';source=src/(module+'.lean')
    source.write_text('import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42FrameCharge\n#check Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_orthonormal_diag_charge\n')
else:
    module='Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank'
    source=src/stem/'M47FrameRank.lean';source.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(repo/stem/'M47FrameRank.lean',source)
    if sha(source)!='a87f62b069a551fdb99fa601f2f030bdb1efb4684f8925b35eeee40e30a13af0':raise RuntimeError('M47 source differs')
target=obj/pathlib.Path(module.replace('.','/')+'.olean');target.parent.mkdir(parents=True,exist_ok=True)
if target.exists():raise RuntimeError('diagnostic output already exists')
env=dict(os.environ);env.update(LEAN_PATH=':'.join(map(str,paths)),LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1')
env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
argv=[str(rt/'bin/lean'),'-j1','--tstack=400000',f'-DmaxHeartbeats={a.heartbeats}',*([f'--memory={a.memory}'] if a.memory else []),'--profile','--root='+str(src),'-o',str(target),str(source)]
out=root/'followup-evidence'/('diagnostic-'+a.phase+'-'+str(a.heartbeats)+a.tag);out.mkdir(exist_ok=False)
def mem():
    return {s.split(':')[0]:s.split(':',1)[1].strip() for s in pathlib.Path('/proc/meminfo').read_text().splitlines()}
initial=mem();samples=[];start=time.monotonic();reason=None
with (out/'compiler.log').open('wb') as log:
    proc=subprocess.Popen(argv,cwd=src,env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
    while proc.poll() is None:
        t=time.monotonic()-start;m=mem()
        try:
            s={v.split(':')[0]:v.split(':',1)[1].strip() for v in pathlib.Path(f'/proc/{proc.pid}/status').read_text().splitlines() if ':' in v}
            detail=pathlib.Path(f'/proc/{proc.pid}/stat').read_text().split(') ',1)[1].split()
            samples.append({'seconds':t,'VmRSS':s.get('VmRSS'),'VmHWM':s.get('VmHWM'),'VmSize':s.get('VmSize'),'threads':s.get('Threads'),'state':s.get('State'),'cpu_user_ticks':detail[11],'cpu_system_ticks':detail[12],'minor_faults':detail[7],'major_faults':detail[9],'MemAvailable':m['MemAvailable'],'Shmem':m['Shmem']})
            if len(samples)%30==1: print(json.dumps(samples[-1]),flush=True)
        except FileNotFoundError:pass
        if t>180:reason='DIAGNOSTIC_WALL_LIMIT_180S'
        if int(m['MemAvailable'].split()[0])<262144:reason='HOST_MEMAVAILABLE_BELOW_256MIB'
        if reason:
            os.killpg(proc.pid,signal.SIGTERM)
            try:proc.wait(5)
            except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGKILL);proc.wait()
            break
        time.sleep(.5)
code=proc.wait()
receipt={'status':'DIAGNOSTIC_ONLY','phase':a.phase,'source_sha256':sha(source),'source_head':subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip(),'argv':argv,'LEAN_PATH':env['LEAN_PATH'],'exit_code':code,'seconds':time.monotonic()-start,'controlled_stop':reason,'initial_memory':initial,'final_memory':mem(),'samples':samples,'compiler_log_sha256':sha(out/'compiler.log'),'M42_reused_object_sha256':sha(m42),'output_object_sha256':sha(target) if target.exists() else None,'proof_qualification':False}
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:receipt[k] for k in ['status','exit_code','seconds','controlled_stop','output_object_sha256']}),flush=True)
print((out/'compiler.log').read_text(errors='replace')[-10000:],flush=True)
raise SystemExit(code if code>=0 else 1)

#!/usr/bin/env python3
"""Resume the remaining audit using hash-bound proof objects from successful preflights.

No recompilation or repeat of candidate bodies is claimed by this driver.
The fresh review combines exact comparison and closure in a single import.
"""
import gzip, hashlib, importlib.util, json, os, shutil, subprocess, sys, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('q',HERE/'qualify_second_scale.py');q=importlib.util.module_from_spec(spec);spec.loader.exec_module(q)
STAGE=HERE/'resumed-stage';OUT=HERE/'resumed';BULK=Path('/dev/shm/r3-s34-followup-resumed')
OUT.mkdir(exist_ok=False);BULK.mkdir(exist_ok=False);STAGE.mkdir(exist_ok=False)
OBJ=STAGE/'objects';OBJ.mkdir()
require=q.require;sha=q.sha
def save(name,value):q.record(OUT/name,value)
cache=json.loads((HERE/'cache-recheck/receipt.json').read_text());require(cache['status']=='PASS' and cache['checked_members']==37011 and cache['errors']==[],'cache audit missing')
require(sha(HERE/'cache-recheck/cache-object-bindings.json.gz')==cache['inventory_sha256'],'cache inventory changed')
runtime=json.loads((HERE/'runtime-recheck/receipt.json').read_text());require(runtime['status']=='PASS' and runtime['errors']==[] and runtime['checked_members']==12770,'runtime audit missing')
require(sha(HERE/'runtime-recheck/members.json')==runtime['members_sha256'],'runtime member receipt changed')
require(sha(q.RUNTIME/'bin/lean')==q.r2.COMPILER_SHA256,'compiler differs')
bindings=[]
for name,module,source in [('fixture','OneSidedSecondScaleExpected',q.SOURCE/q.FIXTURE),('candidate',q.MODULE,q.SOURCE/q.modpath(q.MODULE))]:
    receipt=json.loads((HERE/'preflight'/(name+'.result.json')).read_text())
    require(receipt['exit_code']==0 and not receipt['timed_out'] and receipt['source_sha256']==sha(source),'preflight not bound to current source')
    require(subprocess.check_output(['git','-C',str(q.SOURCE),'show',q.git('rev-parse','HEAD')+':'+(q.FIXTURE if name=='fixture' else str(q.modpath(module)))])==source.read_bytes(),'source differs from committed tree')
    for row in receipt['objects']:
        p=HERE/'stage/objects'/row['path'];require(sha(p)==row['sha256'] and p.stat().st_size==row['bytes'],'preflight object changed')
        dest=OBJ/row['path'];dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest)
    bindings.append({'role':name,'module':module,'source_sha256':sha(source),'receipt_sha256':sha(HERE/'preflight'/(name+'.result.json')),'objects':receipt['objects']})
freeze=q.git('rev-parse','5910f2e5eb');require(subprocess.check_output(['git','-C',str(q.SOURCE),'show',freeze+':'+q.FIXTURE])==(q.SOURCE/q.FIXTURE).read_bytes(),'fixture freeze differs')
require(subprocess.run(['git','-C',str(q.SOURCE),'merge-base','--is-ancestor',freeze,'HEAD']).returncode==0,'fixture freeze not ancestor')
require(subprocess.run(['git','-C',str(q.SOURCE),'cat-file','-e',freeze+':'+str(q.modpath(q.MODULE))],capture_output=True).returncode!=0,'candidate existed at freeze')
require(q.git('status','--porcelain')=='','source tree dirty')
review=(HERE/'passA/sources/R3Exact.lean').read_text()
review='import Step4Closure\n'+review+'\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n  Step4Closure.exportClosure #[\n'+',\n'.join('    (`'+r+', `'+q.MODULE+')' for r,_ in q.ROOTS)+'\n  ] '+json.dumps(str(BULK/'closure.jsonl'))+'\n'
(STAGE/'R3ResumedReview.lean').write_text(review);shutil.copyfile(q.VERIFY/'Step4Closure.lean',STAGE/'Step4Closure.lean')
paths=[OBJ,q.DEPS/'.lake/build/lib/lean',*sorted((q.DEPS/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join(map(str,paths));env['LEAN_NUM_THREADS']='1';env['PATH']=str(q.RUNTIME/'bin')+os.pathsep+env.get('PATH','')
save('inputs.json',{'source_head':q.git('rev-parse','HEAD'),'source_tree':q.git('rev-parse','HEAD^{tree}'),'fixture_freeze':freeze,'preflight_bindings':bindings,'review_sha256':sha(STAGE/'R3ResumedReview.lean'),'exporter_sha256':sha(STAGE/'Step4Closure.lean'),'cache_receipt_sha256':sha(HERE/'cache-recheck/receipt.json'),'runtime_receipt_sha256':sha(HERE/'runtime-recheck/receipt.json'),'driver_sha256':sha(Path(__file__)),'lean_path':list(map(str,paths)),'candidate_objects_reused_from_verified_preflight':True,'fresh_candidate_repeat':False,'proof_acceptance':False})
for p in STAGE.glob('*.lean'):shutil.copyfile(p,OUT/p.name)
shutil.copyfile(Path(__file__),OUT/'driver.py')
state={'status':'RUNNING','stock':'NOT_RUN','closure':'NOT_RUN','fresh_stock_kernel':'NOT_RUN','candidate_repeat':'NOT_RUN','alternate':'NOT_RUN','independent_dependency_rebuild':'NOT_RUN','proof_acceptance':False,'independent_supplier_admitted':False};commands=[]
def command(name,argv,stdout=None,timeout=120):
    log=OUT/(name+'.log');start=time.monotonic();timedout=False;output=stdout.open('xb') if stdout else None
    print('START '+name,flush=True)
    with log.open('xb') as f:
        p=subprocess.Popen(list(map(str,argv)),cwd=STAGE,env=env,stdout=output or f,stderr=f if output else subprocess.STDOUT)
        while True:
            try:p.wait(timeout=20);break
            except subprocess.TimeoutExpired:
                elapsed=time.monotonic()-start
                with (OUT/(name+'.process.jsonl')).open('a') as proc:
                    status=Path('/proc')/str(p.pid)/'status';mem=[x for x in status.read_text().splitlines() if x.startswith(('VmRSS:','VmSize:','Threads:'))] if status.exists() else []
                    proc.write(json.dumps({'seconds':elapsed,'pid':p.pid,'memory':mem})+'\n')
                print('RUNNING '+name+' '+str(round(elapsed))+'s',flush=True)
                if elapsed>=timeout:timedout=True;p.kill();p.wait();break
    if output:output.close()
    row={'argv':list(map(str,argv)),'cwd':str(STAGE),'exit_code':p.returncode,'seconds':time.monotonic()-start,'timed_out':timedout,'timeout_seconds':timeout,'log_sha256':sha(log)}
    if stdout:row.update(stdout_sha256=sha(stdout),stdout_bytes=stdout.stat().st_size)
    save(name+'.command.json',row);commands.append({'name':name,**row});text=log.read_text(errors='replace');q.r2.check_command_result(p.returncode,text)
    print('PASS '+name,flush=True);return text
def compile(module,large=False):
    obj=OBJ/(module+'.olean');args=[q.RUNTIME/'bin/lean','-j1']+(['--tstack=400000'] if large else [])+['--root='+str(STAGE),'-o',obj,'-i',obj.with_suffix('.ilean'),module+'.lean']
    return command('compile-'+module,args)
try:
    compile('Step4Closure')
    state['axioms']=q.checks.check_stock_log(compile('R3ResumedReview',True),[r for r,_ in q.ROOTS]);state['stock']='STOCK_EXACT_PASS'
    state['closure_audit']=q.r2.audit_graph(BULK/'closure.jsonl',[(r,q.MODULE) for r,_ in q.ROOTS],[q.MODULE],'s34slack-followup-second-scale',{'forbidden_exact_additions':sorted(q.checks.FORBIDDEN),'required_actual_inputs':['Real.exp_mul','Real.rpow_def_of_pos','Real.tendsto_exp_atTop','Real.tendsto_log_atTop']})
    state['closure']='CLOSURE_PASS';save('closure-audit.json',state['closure_audit']);q.gzcopy(BULK/'closure.jsonl',OUT/'closure.jsonl.gz')
    export=BULK/'receiving-terms.export.jsonl';command('stock-export',[q.RUNTIME/'bin/leanexport','R3ResumedReview','--','R3S34Fresh.receiver_0','R3S34Fresh.receiver_1'],stdout=export)
    state['stock_export']={'bytes':export.stat().st_size,'sha256':sha(export)};q.gzcopy(export,OUT/'receiving-terms.export.jsonl.gz')
    text=command('fresh-stock-kernel-export',[q.RUNTIME/'bin/leanchecker','--from-export',export])
    require('Lean default kernel accepts the solution' in text,'fresh kernel acceptance missing');state['fresh_stock_kernel']='NARROW_EXPORT_FRESH_STOCK_PASS';state['status']='STOCK_EXACT_CLOSURE_NARROW_FRESH_KERNEL_PASS'
except Exception as error:
    state['status']='FAILED_OR_BLOCKED';state['error']=str(error);raise
finally:
    objects={}
    for p in OBJ.rglob('*'):
        if p.is_file():
            rel=p.relative_to(OBJ);dst=OUT/'objects'/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dst);objects[str(rel)]={'bytes':p.stat().st_size,'sha256':sha(p)}
    state['objects']=objects;state['commands']=commands;save('result.json',state)

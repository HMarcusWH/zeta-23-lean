#!/usr/bin/env python3
"""Narrow orchestration of unchanged central checkers for two new analytic roots.

This is not a production compact-stage or original-unit admission receipt.
Dependencies are authenticated cached objects, not independently rebuilt sources.
"""
from __future__ import annotations
import argparse, gzip, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

OWNER = Path('/workspace/scratch/b2a1d54d1f2c')
SOURCE = OWNER / 'repo'
REFERENCE = Path('/workspace/scratch/76d4383f8447/pr333-r2')
VERIFY = REFERENCE / 'verification/step4-pr333'
RUNTIME = Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux')
DEPS = Path('/tmp/r3-gwin-deps')
STAGE = Path('/dev/shm/r3-s34-followup-stage')
BULK = Path('/dev/shm/r3-s34-followup-bulk')
SMALL = OWNER / 'followup/qualification'
MODULE = 'Zeta23Arithmetic.Research.Step4Compression.S34Slack.OneSidedSecondScale'
NS = 'Zeta23Arithmetic.Research.Step4Compression.S34Slack.'
FIXTURE = 'verification/step4-pr333/r3-s34slack-followup-20261210/expected/OneSidedSecondScaleExpected.lean'
FIXTURE_SHA = '703edd926ddbbf399a568747c6e0ee1f18a8146faad5715d6daa05f33f3c1214'
ROOTS = [(NS+'eventual_second_scale_lower_of_power','S34SlackR3FollowupExpected.UniformLowerPower'),
         (NS+'eventual_second_scale_lower_critical','S34SlackR3FollowupExpected.CriticalLowerPower')]
sys.path.insert(0,str(VERIFY/'r2-integration-20261210'))
sys.path.insert(0,str(VERIFY/'integration-20261209/analytic'))
sys.path.insert(0,str(VERIFY))
import checks, generate_probes
spec=importlib.util.spec_from_file_location('r3_followup_r2_checker',VERIFY/'r2-integration-20261210/qualify.py')
r2=importlib.util.module_from_spec(spec);spec.loader.exec_module(r2)

def require(ok,msg):
    if not ok: raise ValueError(msg)
def sha(path):
    with Path(path).open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def record(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('x') as f: json.dump(obj,f,indent=2,sort_keys=True);f.write('\n')
def modpath(module): return Path(module.replace('.','/')+'.lean')
def git(*args): return subprocess.check_output(['git','-C',str(SOURCE),*args]).decode().strip()
def write(relative,data):
    p=STAGE/relative;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(data if isinstance(data,bytes) else data.encode())
def gzcopy(source,dest):
    with Path(source).open('rb') as src,Path(dest).open('xb') as raw:
        with gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as out: shutil.copyfileobj(src,out)

def prepare():
    require(sha(SOURCE/FIXTURE)==FIXTURE_SHA,'independent fixture changed')
    freeze=git('rev-parse','5910f2e5eb')
    require(subprocess.check_output(['git','-C',str(SOURCE),'show',freeze+':'+FIXTURE])==(SOURCE/FIXTURE).read_bytes(),'fixture ancestor mismatch')
    STAGE.mkdir(parents=True,exist_ok=True)
    write('OneSidedSecondScaleExpected.lean',(SOURCE/FIXTURE).read_bytes())
    write(modpath(MODULE),(SOURCE/modpath(MODULE)).read_bytes())
    write('Step4Closure.lean',(VERIFY/'Step4Closure.lean').read_bytes())
    rows=[{'root':r,'expected':e,'module':MODULE,'fixture_module':'OneSidedSecondScaleExpected'} for r,e in ROOTS]
    text=generate_probes.consumer(rows,checks)+'\nopen Filter\n'
    wrappers=[]
    for i,(root,expected) in enumerate(ROOTS):
        name=expected.rsplit('.',1)[1]
        m=re.search(r'(?ms)^def '+re.escape(name)+r' : Prop :=\n(.*?)(?=\ndef |\nend |\Z)',(SOURCE/FIXTURE).read_text())
        require(m is not None,'missing literal expectation')
        literal=m.group(1).strip();wrapper='R3S34Fresh.receiver_'+str(i)
        text+='\ntheorem '+wrapper+' :\n'+literal+' :=\n  @'+root+'\n'
        wrappers.append({'wrapper':wrapper,'root':root,'expected':expected,'literal':literal,'fixture_sha256':FIXTURE_SHA})
    write('R3Exact.lean',text)
    controls=generate_probes.control_sources(checks)
    for suffix,(body,_) in controls.items():write('Control'+suffix+'.lean',body)
    wrong='import Lean\nimport '+MODULE+'\n'+checks.BINDER_HELPER+'\nopen Filter\nnoncomputable section\n'
    wrong+='def R3S34Negative.WrongSign : Prop :=\n'+wrappers[0]['literal'].replace('-R (Real.exp u) ≤ D * x ^ (-1 / 2 + s)','D * x ^ (-1 / 2 + s) ≤ -R (Real.exp u)')+'\n'
    wrong+=checks.exact_probe(ROOTS[0][0],'R3S34Negative.WrongSign')
    write('RejectWrongSign.lean',wrong)
    write('ExportClosure.lean','import Step4Closure\nimport '+MODULE+'\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n  Step4Closure.exportClosure #[\n'+',\n'.join('    (`'+r+', `'+MODULE+')' for r,_ in ROOTS)+'\n  ] '+json.dumps(str(STAGE/'closure-current.jsonl'))+'\n')
    return freeze,controls,wrappers

def run_pass(tag):
    require(tag and all(c.isalnum() or c in '-_' for c in tag),'invalid tag')
    out=SMALL/tag;bulk=BULK/tag
    require(not out.exists() and not bulk.exists(),'pass already exists')
    freeze,controls,wrappers=prepare();out.mkdir();bulk.mkdir(parents=True)
    objects=STAGE/'objects'
    if objects.exists():shutil.rmtree(objects)
    objects.mkdir()
    graph=STAGE/'closure-current.jsonl'
    if graph.exists():graph.unlink()
    paths=[objects,DEPS/'.lake/build/lib/lean',*sorted((DEPS/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    require((paths[1]/'Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.olean').is_file(),'power-asymptotics cache unavailable')
    runtime=json.loads((SMALL/'runtime-recheck/receipt.json').read_text())
    require(runtime['status']=='PASS' and runtime['errors']==[] and runtime['checked_members']==12770 and Path(runtime['installed_root']).resolve()==RUNTIME.resolve(),'runtime authentication missing')
    require(sha(SMALL/'runtime-recheck/members.json')==runtime['members_sha256'],'runtime member receipt changed')
    require(sha(RUNTIME/'bin/lean')==r2.COMPILER_SHA256,'compiler binary mismatch')
    env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join(map(str,paths));env['LEAN_NUM_THREADS']='1';env['PATH']=str(RUNTIME/'bin')+os.pathsep+env.get('PATH','')
    sources={str(p.relative_to(STAGE)):{'sha256':sha(p),'bytes':p.stat().st_size} for p in STAGE.rglob('*.lean') if objects not in p.parents}
    for rel in sources:
        p=out/'sources'/rel;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(STAGE/rel,p)
    inputs={'source_head':git('rev-parse','HEAD'),'source_tree':git('rev-parse','HEAD^{tree}'),'source_status':git('status','--porcelain'),'fixture_freeze':freeze,'fixture_sha256':FIXTURE_SHA,'source_files':sources,'lean_path':list(map(str,paths)),'driver_sha256':sha(Path(__file__)),'runtime_receipt_sha256':sha(SMALL/'runtime-recheck/receipt.json'),'reused_checkers':{str(p.relative_to(REFERENCE)):sha(p) for p in [VERIFY/'r2-integration-20261210/qualify.py',VERIFY/'r2-integration-20261210/generate_probes.py',VERIFY/'integration-20261209/analytic/checks.py',VERIFY/'Step4Closure.lean']},'dependency_objects':'CACHED_NOT_INDEPENDENTLY_REBUILT','proof_acceptance':False,'independent_supplier_admitted':False}
    record(out/'inputs.json',inputs);record(out/'receiving-terms.json',wrappers);shutil.copyfile(Path(__file__),out/'driver.py')
    commands=[];state={'status':'RUNNING','stock':'NOT_RUN','closure':'NOT_RUN','fresh_stock_kernel':'NOT_RUN','repeat':'NOT_RUN','alternate':'NOT_RUN','independent_dependency_rebuild':'NOT_RUN','proof_acceptance':False,'independent_supplier_admitted':False}
    def command(name,argv,reject=None,stdout=None,timeout=240):
        log=out/(name+'.log');start=time.monotonic();timedout=False
        print('START '+name,flush=True)
        output=stdout.open('xb') if stdout else None
        with log.open('xb') as stream:
            proc=subprocess.Popen(list(map(str,argv)),cwd=STAGE,env=env,stdout=output or stream,stderr=stream if output else subprocess.STDOUT)
            while True:
                try:proc.wait(timeout=20);break
                except subprocess.TimeoutExpired:
                    elapsed=time.monotonic()-start
                    with (out/(name+'.process.jsonl')).open('a') as f:
                        status=Path('/proc')/str(proc.pid)/'status'
                        mem=[s for s in status.read_text().splitlines() if s.startswith(('VmRSS:','VmSize:','Threads:'))] if status.exists() else []
                        f.write(json.dumps({'seconds':elapsed,'pid':proc.pid,'memory':mem})+'\n')
                    print('RUNNING '+name+' '+str(round(elapsed))+'s',flush=True)
                    if elapsed>=timeout:timedout=True;proc.kill();proc.wait();break
        if output:output.close()
        row={'argv':list(map(str,argv)),'cwd':str(STAGE),'exit_code':proc.returncode,'seconds':time.monotonic()-start,'timed_out':timedout,'timeout_seconds':timeout,'log_sha256':sha(log),'rejection_marker':reject}
        if stdout:row.update(stdout_sha256=sha(stdout),stdout_bytes=stdout.stat().st_size)
        record(out/(name+'.command.json'),row);commands.append({'name':name,**row})
        text=log.read_text(errors='replace');r2.check_command_result(proc.returncode,text,reject)
        print('PASS '+name,flush=True);return text
    def compile(module,reject=None,export=False):
        obj=objects/modpath(module).with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
        cmd=[RUNTIME/'bin/lean','-j1']+(['--tstack=400000'] if export else [])+['--root='+str(STAGE),'-o',obj,'-i',obj.with_suffix('.ilean'),modpath(module)]
        text=command('compile-'+module,cmd,reject)
        if reject is None:require(obj.is_file(),'compiler emitted no object')
        return text
    try:
        version=command('compiler-version',[RUNTIME/'bin/lean','--version'])
        require('4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version,'compiler version mismatch')
        compile('OneSidedSecondScaleExpected');compile(MODULE)
        for suffix,(_,diagnostic) in controls.items():
            text=compile('Control'+suffix,diagnostic)
            if diagnostic is None:checks.check_stock_log(text,['R2ProbeControl.actual'])
        compile('RejectWrongSign',checks.TYPE_FAILURE)
        state['axioms']=checks.check_stock_log(compile('R3Exact'),[r for r,_ in ROOTS]);state['stock']='STOCK_EXACT_PASS'
        compile('Step4Closure');compile('ExportClosure',export=True)
        state['closure_audit']=r2.audit_graph(graph,[(r,MODULE) for r,_ in ROOTS],[MODULE],'s34slack-followup-second-scale',{'forbidden_exact_additions':sorted(checks.FORBIDDEN),'required_actual_inputs':['Real.exp_mul','Real.rpow_def_of_pos','Real.tendsto_exp_atTop','Real.tendsto_log_atTop']})
        state['closure']='CLOSURE_PASS';record(out/'closure-audit.json',state['closure_audit']);shutil.copyfile(graph,bulk/'closure.jsonl');gzcopy(graph,out/'closure.jsonl.gz')
        retained={}
        for p in objects.rglob('*'):
            if p.is_file():
                rel=p.relative_to(objects);dest=out/'objects'/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest)
                retained[str(rel)]={'sha256':sha(p),'bytes':p.stat().st_size}
        state['retained_objects']=retained
        export=bulk/'receiving-terms.export.jsonl'
        command('stock-export',[RUNTIME/'bin/leanexport','R3Exact','--',*[r['wrapper'] for r in wrappers]],stdout=export)
        state['stock_export']={'sha256':sha(export),'bytes':export.stat().st_size};gzcopy(export,out/'receiving-terms.export.jsonl.gz')
        text=command('fresh-stock-kernel-export',[RUNTIME/'bin/leanchecker','--from-export',export])
        require('Lean default kernel accepts the solution' in text,'fresh export acceptance missing')
        state['fresh_stock_kernel']='NARROW_EXPORT_FRESH_STOCK_PASS';state['status']='STOCK_EXACT_CLOSURE_NARROW_FRESH_KERNEL_PASS'
        require(all(sha(STAGE/rel)==v['sha256'] for rel,v in sources.items()),'source changed during run')
    except Exception as error:
        state['status']='FAILED_OR_BLOCKED';state['error']=str(error);raise
    finally:
        state['commands']=commands;record(out/'result.json',state)

def compare(a,b):
    left,right=SMALL/a,SMALL/b
    x,y=[json.loads((p/'result.json').read_text()) for p in [left,right]]
    i,j=[json.loads((p/'inputs.json').read_text()) for p in [left,right]]
    require(all(v['status']=='STOCK_EXACT_CLOSURE_NARROW_FRESH_KERNEL_PASS' for v in [x,y]),'both full narrow passes required')
    for key in ['source_files','lean_path','driver_sha256','runtime_receipt_sha256','reused_checkers']:require(i[key]==j[key],'repeat input differs: '+key)
    require(x['retained_objects']==y['retained_objects'],'object inventories differ')
    for rel,meta in x['retained_objects'].items():require((left/'objects'/rel).read_bytes()==(right/'objects'/rel).read_bytes(),'raw object differs: '+rel)
    require(x['closure_audit']==y['closure_audit'] and (BULK/a/'closure.jsonl').read_bytes()==(BULK/b/'closure.jsonl').read_bytes(),'closure differs')
    require(x['stock_export']==y['stock_export'] and (BULK/a/'receiving-terms.export.jsonl').read_bytes()==(BULK/b/'receiving-terms.export.jsonl').read_bytes(),'stock export differs')
    require(x['axioms']==y['axioms'],'axiom reports differ')
    result={'status':'REPEAT_PASS','first':a,'second':b,'same_logical_paths':True,'objects':x['retained_objects'],'closure':x['closure_audit'],'axioms':x['axioms'],'raw_object_bytes_equal':True,'raw_closure_bytes_equal':True,'raw_export_bytes_equal':True,'independent_dependency_rebuild':'NOT_RUN','alternate':'NOT_RUN','proof_acceptance':False,'independent_supplier_admitted':False}
    record(SMALL/(a+'-'+b+'-repeat.json'),result);print(json.dumps({'status':result['status'],'declarations':x['closure_audit']['declarations'],'objects':len(x['retained_objects'])}))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);sub=parser.add_subparsers(dest='action',required=True)
    p=sub.add_parser('pass');p.add_argument('tag');p=sub.add_parser('compare');p.add_argument('first');p.add_argument('second');args=parser.parse_args()
    if args.action=='pass':run_pass(args.tag)
    else:compare(args.first,args.second)

"""Finite mutation tests for M27 source-intake checks (not Lean tests)."""
import copy, hashlib, json, pathlib
from intake_gate import validate_new_intake, challenge, permitted, NEW_SCOPES, OLD_ATTR, require
HERE=pathlib.Path(__file__).resolve().parent
if (HERE/'candidate_payload.json').is_file():
    P=json.loads((HERE/'candidate_payload.json').read_text())
    allfiles={**P['files'],**P['expected'],**P['definitions']}
else:
    record=json.loads((HERE/'M24_M26_INTAKE.json').read_text())
    repo=HERE.parent.parent
    allfiles={p:(repo/p).read_text() for p in record['file_blobs']}
    P={'roots':record['roots'],'blob_shas':record['file_blobs'],
       'attributed_modules':record['attributed_modules'],
       'expected':{p:allfiles[p] for p in record['expected_modules']},
       'definitions':{p:allfiles[p] for p in record['definition_modules']}}
freeze='TEST-FROZEN-COMMIT'
def make_record():
    return dict(schema='STEP4_PR333_M24_M26_INTAKE_V1',proof_authority=False,supplier_promotions=0,
        original_contract_units=186,candidate_bodies=59,expected_challenges=59,roots=P['roots'],
        candidate_modules=sorted({r['file'] for r in P['roots']}),definition_modules=sorted(P['definitions']),
        attributed_modules=P['attributed_modules'],expected_modules=sorted(P['expected']),
        expected_source_commit=freeze,file_blobs=P['blob_shas'])
def blob(s):
    b=s.encode();return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def validate(record=None,helpers=None,files=None,expected=None):
    record=make_record() if record is None else record
    helpers=P['roots'] if helpers is None else helpers
    files=allfiles if files is None else files
    expected={path.rsplit('/',1)[1][:-5]:freeze for path in P['expected']} if expected is None else expected
    def git(*args):
        ref,path=args[1].split(':',1)
        return blob((allfiles if ref==freeze else files)[path])
    return validate_new_intake(record,set(files),helpers,expected,git,files.__getitem__)
def mutate(key,value):
    r=copy.deepcopy(make_record());r[key]=value;return r
n=0
def check(ok,label):
    global n;require(ok,label);n+=1
def reject(label,fn):
    global n
    try:fn()
    except (ValueError, KeyError):n+=1;return
    raise ValueError('mutation accepted: '+label)
check(validate()['intake_roots']==59,'baseline')
for k,v in [('proof_authority',True),('supplier_promotions',1),('original_contract_units',185),('candidate_bodies',58),('expected_challenges',58),('attributed_modules',[]),('definition_modules',[]),('expected_modules',[]),('roots',[]),('file_blobs',{})]:
    reject(k,lambda k=k,v=v:validate(record=mutate(k,v)))
reject('missing helper',lambda:validate(helpers=P['roots'][:-1]))
reject('duplicate helper',lambda:validate(helpers=P['roots'][:-1]+[P['roots'][0]]))
for field,value in [('covers',['S3.09']),('proof_authority',True),('status','PROVED'),('epoch','native'),('expected_provenance','REVIEWED'),('source_class','attributed'),('replay_scope','original')]:
    rows=copy.deepcopy(P['roots']);rows[5][field]=value;r=make_record();r['roots']=rows
    reject(field,lambda rows=rows,r=r:validate(record=r,helpers=rows))
for p in allfiles:
    bad=dict(allfiles);bad[p]+='\n-- tamper\n'
    reject('tampered '+p,lambda bad=bad:validate(files=bad))
for r in P['roots']:
    code=challenge(r['root'],r['expected']);check('Meta.isDefEq actual wanted' in code and code.count('STEP4_M27_EXACT_TYPE_PASS')==1,'challenge')
    check(permitted(r['file'],r['replay_scope'],make_record()),'scope allowed')
    check(not permitted(r['file'],'original',make_record()),'original isolation')
    if r['source_class']=='attributed':check(not permitted(r['file'],'continuation-intake-core',make_record()),'attr isolation')
    if r['replay_scope']!='continuation-intake-population':check(not permitted(r['file'],'continuation-intake-population',make_record()),'population isolation')
reject('bad identifier',lambda:challenge('Fake;bad','Test.Expected'))
check(not permitted(OLD_ATTR,'continuation-intake-core',make_record()),'old attr isolated')
check(permitted(OLD_ATTR,'continuation-intake-attributed',make_record()),'old attr admitted in attributed')
print(json.dumps({'status':'PASS','checks':n,'classification':'SOURCE_GATE_MUTATION_CONTROLS_NOT_PROOF','proof_authority':False},sort_keys=True))

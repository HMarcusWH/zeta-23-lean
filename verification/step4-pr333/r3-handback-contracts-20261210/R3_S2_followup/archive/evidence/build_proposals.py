from pathlib import Path
import hashlib, importlib.util, json, shutil, subprocess

ROOT = Path('/workspace/scratch/cc4fc96d5454')
REPO = ROOT / 'repo'
OUT = ROOT / 'followup_delivery'
OUT.mkdir(exist_ok=True)
PREFIX = 'Zeta23.Step4Compression.Weighted.S2.'
FP = 'verification/step4-pr333/r3-s2-followup-20261210/'
SP = 'Zeta23/Step4Compression/Weighted/S2/'

def ident(path, rel=None):
    b = path.read_bytes()
    return {'path': rel or str(path.relative_to(ROOT)), 'bytes': len(b),
            'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def make(i, root, module, expected, fixture, scope, premises, freeze, provenance):
    src, fix = SP+module+'.lean', FP+fixture+'.lean'
    return {'id': f'R3-07.F{i:02}', 'root': PREFIX+root, 'module': PREFIX+module,
            'source': src, 'source_identity': ident(REPO/src, src),
            'expected': 'R3S2FollowupExpected.'+expected,
            'fixture': fix, 'fixture_identity': ident(REPO/fix, fix),
            'fixture_module': 'R3FollowupExpected.'+fixture,
            'literal_fixture_contents': (REPO/fix).read_text(),
            'scope': scope, 'actual_extra_premises': premises,
            'fixture_local_freeze_commit': freeze, 'fixture_provenance': provenance,
            'status': 'CANDIDATE_UNCOMPILED' if i <= 4 else 'SUPPORT_CHECK_STATUS_IN_SEPARATE_RECEIPT',
            'proof_acceptance': False, 'original_unit_discharge': []}

rows = [
    make(1,'actual_boundary_cesaro','ActualBoundaryFrequency','ActualBoundaryCesaro',
         'ExpectedBoundaryFrequency','r3-s2-actual-frequency',
         ['SevenEighthsNonvanishing','AllowedPrime d'],
         '8e772fdd65e9ed48ef19fdc41a99c4d2c1daecd9',
         'PROSPECTIVE_LITERAL_ACTUAL_FIXTURE_WITH_EXPLICIT_SCOPE_AND_ALPHA_RENAME_SUCCESSORS'),
    make(2,'actual_boundary_frequency_posSemidef','ActualBoundaryFrequency','ActualBoundaryFrequencyPSD',
         'ExpectedBoundaryFrequency','r3-s2-actual-frequency',
         ['SevenEighthsNonvanishing','AllowedPrime d','same-prime eventual coefficient-one upper','distinct finite frequencies'],
         '8e772fdd65e9ed48ef19fdc41a99c4d2c1daecd9',
         'PROSPECTIVE_LITERAL_ACTUAL_FIXTURE_WITH_EXPLICIT_SCOPE_AND_ALPHA_RENAME_SUCCESSORS'),
    make(3,'entireL_boundary_tail_le_explicit','SignedBoundaryTail','EntireLBoundaryTailExplicit',
         'ExpectedSignedBoundaryTail','r3-s2-explicit-tail',
         ['q is nonzero','5 <= N'],
         '6a9c918af23e4ef9e576271cdee4aa2955ed4910',
         'PROSPECTIVE_LITERAL_ACTUAL_FIXTURE'),
    make(4,'signed_boundary_tail_le_explicit','SignedBoundaryTail','SignedBoundaryTailExplicit',
         'ExpectedSignedBoundaryTail','r3-s2-explicit-tail',
         ['d is prime','5 <= N'],
         'f39b6b39f4da0fbf6729aa26eec93614fa416f33',
         'PROSPECTIVE_LITERAL_ACTUAL_FIXTURE_WITH_EXPLICIT_IMPORT_SUCCESSOR'),
    make(5,'log_tail_step','LogTailBound','LogTailStep',
         'ExpectedLogTailSupport','r3-s2-log-tail-support',
         ['1 <= A','5 <= x'],
         '631f71acc79acceaf587ab71fb18ee7c5aeadd8e',
         'RETROSPECTIVE_TO_PROTOTYPE_BEFORE_CANONICAL_PROMOTION_NOT_INDEPENDENT_QUALIFICATION_FIXTURE'),
    make(6,'log_tail_partial','LogTailBound','LogTailPartial',
         'ExpectedLogTailSupport','r3-s2-log-tail-support',
         ['1 <= A','5 <= N'],
         '631f71acc79acceaf587ab71fb18ee7c5aeadd8e',
         'RETROSPECTIVE_TO_PROTOTYPE_BEFORE_CANONICAL_PROMOTION_NOT_INDEPENDENT_QUALIFICATION_FIXTURE'),
]

generator_rel = 'verification/step4-pr333/r2-integration-20261210/generate_probes.py'
spec = importlib.util.spec_from_file_location('r2_actual_generator',REPO/generator_rel)
generator = importlib.util.module_from_spec(spec); spec.loader.exec_module(generator)
helper = generator.load_comparator(REPO)
packet = ROOT/'work/followup/generated-probes'
packet.mkdir(exist_ok=True)
for row in rows:
    dst = packet/'source'/Path(row['fixture_module'].replace('.','/')+'.lean')
    dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(REPO/row['fixture'],dst)
for scope in sorted({r['scope'] for r in rows}):
    group = [r for r in rows if r['scope']==scope]
    dst = packet/'source/R3FollowupProbe'/('Check'+generator.module_stem(scope)+'.lean')
    dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_text(generator.consumer(group,helper))

proposal = {'schema':'R3_S2_FOLLOWUP_PROPOSED_ROOTS_V1','assignment':'R3-07',
    'assigned_base':'9f62bf89b4e86adcdfea155c2322859bed000bdd',
    'incremental_base_hosted':'b62a4dc4164e508ea5f2869f2beaeea3b3bc2d23',
    'proposal_only':True,'frozen_registry_modified':False,'proof_acceptance':False,
    'independent_supplier_admitted':False,'full_qualification':False,
    'allowed_axioms':['propext','Classical.choice','Quot.sound'],
    'forbidden_routes':['historical/hybrid arithmetic upper','S2.Calibration','hidden RH/GRH',
        'assumed all-height nonvanishing beyond stated hNV','circular terminal','unresolved origins'],
    'required_gates':['independent fixture where required','fresh candidate','literal type/universe/binder',
        'axioms','four-channel transitive dependency origins','fresh stock repeat',
        'independent dependency rebuild','alternate checker','central admission'],
    'roots':rows,
    'paper_only_actual_mass_supplier':{'statement':'For each T>=0 one allowed d satisfies TwistsAvoid d (7/8) T and actual grouped boundary mass <49/1000<1/20',
        'hNV_required_for_mass':False,'hNV_required_for_endpoint_receiver':True,
        'formalized':False,'missing_formal_inputs':['uniform actual bad-prime bound from Montgomery density','authenticated fixed-conductor finite zero certificate']},
    'claim_status':['RH_OPEN','C1_OPEN','STEP4_INDEPENDENT_SUPPLIER_OPEN'],
    'consumer_generation':'Uses unchanged R2 consumer() and comparator functions; no registry admission or generation-validation bypass is represented as qualification.'}
history_path = ROOT/'work/followup/hosted_source_history.json'
if history_path.exists():
    history=json.loads(history_path.read_text())
    mapping={r['local']:r['hosted'] for r in history}
    for row in rows:
        row['fixture_hosted_freeze_commit']=mapping.get(row['fixture_local_freeze_commit'])
    proposal['fixture_history']=history
target=OUT/'R3_S2_followup_proposed_roots.json'
target.write_text(json.dumps(proposal,indent=2,ensure_ascii=False)+'\n')
packet_record={'status':'GENERATED_SOURCE_ONLY_NOT_COMPILED','proof_acceptance':False,
    'generator':ident(REPO/generator_rel,generator_rel),
    'comparators':[ident(REPO/p,p) for p in generator.COMPARATORS],
    'root_ids':[r['id'] for r in rows],
    'files':[ident(p,str(p.relative_to(packet))) for p in sorted(packet.rglob('*.lean'))]}
(packet/'manifest.json').write_text(json.dumps(packet_record,indent=2)+'\n')
print(json.dumps({'roots':len(rows),'actual_roots':4,'retrospective_support_roots':2,
                  'proposal':str(target),'generated_consumers':3}))

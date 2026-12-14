#!/usr/bin/env python3
"""Continue the original source-only chain after exact missing-object recovery.

Revalidate the untouched compatibility stage before retrying r23. All historical
commands and validators are unchanged; this script never invokes Lean or Lake.
"""
import argparse
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

SCRIPT=Path('/workspace/scratch/a57114a0f8e5/evidence/prepare_s4q_sparse.py')
spec=importlib.util.spec_from_file_location('pinned_stage_orchestration',SCRIPT)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
p=argparse.ArgumentParser()
p.add_argument('--attempt',type=int,default=1)
a=p.parse_args()
REPO=Path('/workspace/scratch/a57114a0f8e5/repo')
WORK=Path('/tmp/s4q-historical-v2')
STAGE=Path('/tmp/s4q-stage-v6')
OUT=Path('/tmp/s4q-qualification-recovery/stage-receipts-v6')
HEAD='dc0846a2a4743f69b3ac1bfb9a1c0ed316692ce0'
m.require(m.text(REPO,'rev-parse','HEAD')==HEAD,'candidate changed')
m.require(not m.text(REPO,'status','--porcelain','--untracked-files=all'),'candidate is dirty')
for name,ref in m.PINS.items():
    m.require(m.text(WORK/name,'rev-parse','HEAD')==ref,'historical pin differs')
    m.require(not m.text(WORK/name,'status','--porcelain','--untracked-files=all'),'historical worktree dirty')
env={**m.ENV,'STEP4_REPLAY_SCOPE':'continuation-intake-core',
     'STEP4_REPLAY_PURPOSE':'stock','STEP4_SUCCESSOR_EXPECTED_FREEZE':m.FREEZE}
py=[sys.executable,'-B']
m.run_logged(f'05-overlay-verify-before-retry-{a.attempt}',[
    *py,'-m','research.RHRC.integration.opica_round7_unified_compression.stage_overlay',
    'verify',str(STAGE),str(OUT/'r23')],WORK/'parent',OUT,env)
m.run_logged(f'06-r23-retry-{a.attempt}',[
    *py,'verification/step4-pr333/replay_successor.py','compact',str(STAGE),
    str(OUT/'r23'),'prepare'],WORK/'r23',OUT,env)
m.run_logged(f'07-current-attempt-{a.attempt}',[
    *py,str(REPO/'verification/step4-pr333/s3_direct.py'),'prepare',str(STAGE),str(OUT)],
    REPO,OUT,env)
m.require((STAGE/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0','toolchain differs')
manifest=json.loads((STAGE/'lake-manifest.json').read_text())
m.require([r['rev'] for r in manifest['packages'] if r['name']=='mathlib']==
          ['56a005855ea17e0b0958f73ec801ae140b0a1679'],'Mathlib differs')
m.require(not any((STAGE/'.lake/build').rglob('*.olean*')),'inherited project compiler objects')
receipts=[]
for path in sorted(OUT.rglob('*.json')):
    receipts.append({'path':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                     'bytes':path.stat().st_size})
result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status':'PINNED_SOURCE_STAGE_PREPARED_AFTER_AUTHENTIC_OBJECT_RECOVERY',
        'stage':str(STAGE),'candidate_head':HEAD,'candidate_tree':m.text(REPO,'rev-parse','HEAD^{tree}'),
        'historical_pins':m.PINS,'expected_freeze':m.FREEZE,
        'initial_attempt_log':'/tmp/s4q-qualification-recovery/stage-prepare-v6.log',
        'continued_attempt':a.attempt,'original_historical_validators_modified':False,
        'orchestration_sha256':hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),
        'continuation_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_receipts':receipts,'lean_build_run':False,'proof_acceptance':False,
        'current_candidate_composition_policy_admission':False,'scientific_admission':False}
m.write_json(OUT/'prepared-stage.json',result)
print(result['status'],flush=True)
print(str(OUT/'prepared-stage.json'),flush=True)

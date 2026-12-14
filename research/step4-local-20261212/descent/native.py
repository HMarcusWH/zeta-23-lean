"""Independent Rust admissions for all 53 LPs plus optimized Python on the 32 coupled cases."""
import importlib.util
import hashlib
import json
from pathlib import Path
import subprocess
import sys

def main():
    e,f,m,h,b,out=map(lambda z:Path(z).resolve(),sys.argv[1:])
    spec=importlib.util.spec_from_file_location('z23',e/'verification/replay_zeta23.py')
    v=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    v.require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=e,text=True).strip()
              =="bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884",'checkout')
    out.mkdir(exist_ok=False,parents=True)
    policy=out/'policy.json'
    policy.write_bytes(v.run(b,'policy').stdout)
    proofs=hashlib.sha256()
    for part,root,count,prefix in [('filter',f,13,'lp.'),('moments',m,8,'lp.'),('multi',h,32,'')]:
        cases=sorted(root.glob('*/'+prefix+'proof.json'))
        v.require(len(cases)==count,'record count')
        for proof in cases:
            goal=proof.with_name(prefix+'goal.json')
            changed=proof.with_name(prefix+'changed.json')
            if part=='multi':
                verified=v.run(sys.executable,'-OB',v.PYTHON,proof,goal).stdout
                v.require(verified.replace(b'\r\n',b'\n')==goal.read_bytes(),'optimized Python agreement')
                reject=v.run(sys.executable,'-OB',v.PYTHON,proof,changed,expected_exit=1).stderr.strip()
                v.require(reject==b'proof-v1 replay failed: independently supplied goal differs '
                                  b'from the exact conclusion','optimized Python rejection')
            adm=v.run(b,'verify',proof,goal,policy).stdout
            v.check_receipt(json.loads(adm),json.loads(goal.read_bytes()),proof,goal,policy)
            failure=json.loads(v.run(b,'verify',proof,changed,policy,expected_exit=1).stdout)
            v.require(failure=={'message':'independent target mismatch','phase':'replay',
                                'status':'rejected'},'unexpected Rust rejection')
            proofs.update(proof.read_bytes())
            (out/(part+'-'+proof.parent.name+'.json')).write_bytes(adm)
        print(part,'Rust accepted',count,'and rejected',count,flush=True)
    print('Optimized Python accepted 32 and rejected 32 coupled goals.')
    print('Proof concatenation SHA256',proofs.hexdigest())

if __name__=="__main__":
    main()

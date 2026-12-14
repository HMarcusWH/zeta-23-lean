"""Replay all admitted proofs against independent goals and altered claims."""
from pathlib import Path
import sys

repo,root=map(Path,sys.argv[1:])
sys.path.insert(0,str(repo/'verification'))
from check_proof_v1 import ReplayError, canonical, read_wire, replay

a=b=0
for path in sorted(root.iterdir()):
    proof=read_wire(path/'lp.proof.json')
    expected=path/'lp.goal.json'
    result=replay(proof,read_wire(expected))
    if canonical(result)!=expected.read_bytes():
        raise ValueError(f"{path} output mismatch")
    a+=1
    for bad in sorted(path.glob('*.changed.json')):
        try:
            replay(proof,read_wire(bad))
        except ReplayError as exc:
            if "independently supplied goal differs" not in str(exc):
                raise
            b+=1
        else:
            raise ValueError(f"{path} accepted altered target")
print("Python checker",sys.flags.optimize,"accepted",a,"rejected",b)

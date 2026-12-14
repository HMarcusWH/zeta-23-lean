"""Prove two polynomial identities for a whole family of normalized rays.

python3 -B cone.py /absolute/path/to/Encabulator /fresh/output/path
Requires Python with SymPy, Git and Node. No ODE or zeta fact is assumed here.
"""
import json
from pathlib import Path
import subprocess
import sys
import sympy as sp

REV = 'bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884'
root, out = [Path(p).resolve() for p in sys.argv[1:]]
if subprocess.check_output(["git","rev-parse","HEAD"], cwd=root,text=True).strip()!=REV:
    raise ValueError("wrong checkout")
subprocess.run(["git","diff","--quiet","HEAD"], cwd=root,check=True)
out.mkdir(parents=True,exist_ok=False)
v = x,y,r,s = sp.symbols("x y r s")
a,c = x**2+sp.Rational(1,4), y**2+sp.Rational(1,4)
b,d = r**2+sp.Rational(1,2), s**2+sp.Rational(1,2)
D = a*d+b*c
if sp.expand(D-a*d-c*b) or sp.expand(b*d-d*b):
    raise ArithmeticError("barycentric identity failed")

def poly(t):
    return [dict(exponents=list(e),coefficient=str(coeff))
            for e,coeff in sorted(sp.Poly(t,*v).terms()) if coeff]

js = r"""
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {verifySemialgebraicBound as verify} from "./companions/proof-runtime/domains/ideal.mjs";
const {problem:p,witness:w}=JSON.parse(readFileSync(process.argv[1],"utf8"));
assert.equal(verify(p,w),true);
assert.equal(verify(p,{...w,kind:"upper"}),false);
assert.equal(verify(p,{...w,value:"1/1000000"}),false);
for (let i=0;i<w.remainder.length;i++) {
  assert.equal(verify(p,{...w,remainder:w.remainder.filter((_,j)=>i!==j)}),false);
}
console.log("accepted 1, rejected "+(2+w.remainder.length));
"""
for name,obj,fs in [
    ('denominator',D-sp.Rational(1,4),[x/2,x/2,y/2,y/2,r/2,s/2,x*s,y*r]),
    ('mass',4*D-(b+d),[x,x,y,y,2*x*s,2*y*r])]:
    if sp.expand(obj-sum(t**2 for t in fs)) != 0:
        raise ArithmeticError("sum of squares failed")
    problem=dict(variables=4,objective=poly(obj),equalities=[],inequalities=[])
    witness=dict(kind="lower",value="0",remainder=list(map(poly,fs)),
                 equalityMultipliers=[],inequalityMultipliers=[])
    record=out/(name+'.json')
    record.write_text(json.dumps(dict(problem=problem,witness=witness),sort_keys=True,indent=2)+'\n')
    print(name,subprocess.check_output(["node","--input-type=module","-e",js,record],
                                       cwd=root,text=True).strip())

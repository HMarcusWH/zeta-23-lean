"""Run the two real polynomial checks in Scattering.md via SymPy and Encabulator.

python3 -IB checks.py /absolute/path/to/Encabulator
The recorded run used bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884.
No git operations, no zeta samples.
"""
from fractions import Fraction
from math import factorial
from pathlib import Path
import json
import subprocess
import sys
import sympy as sp

js = r"""
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {verifySemialgebraicBound as verify} from "./companions/proof-runtime/domains/ideal.mjs";
const {problem:p,witness:w}=JSON.parse(readFileSync(0,"utf8"));
assert.equal(verify(p,w),true);
let n=0;
function reject(candidate){assert.equal(verify(p,candidate),false); n++;}
reject({...w,kind:"upper"});
reject({...w,value:"1/1000000"});
for (let i=0;i<w.remainder.length;i++)
  reject({...w,remainder:w.remainder.filter((_,j)=>i!==j)});
for (const k of ["equalityMultipliers","inequalityMultipliers"])
  for(let i=0;i<w[k].length;i++)
    reject({...w,[k]:w[k].map((c,j)=>i===j?[]:c)});
console.log("accepted 1, rejected "+n);
"""


def check(name, variables, obj, rem, inequalities, equalities):
    def poly(t):
        return [dict(exponents=list(e), coefficient=str(c))
                for e, c in sorted(sp.Poly(t, *variables).terms()) if c]

    def sos(fs):
        return sum(f**2 for f in fs)

    residual = obj - sos(rem) - sum(g*sos(fs) for g, fs in inequalities)
    residual -= sum(h*d for h, d in equalities)
    if sp.expand(residual) != 0:
        raise ArithmeticError("polynomial identity failed")
    problem = dict(variables=len(variables), objective=poly(obj),
                   inequalities=[dict(polynomial=poly(g), relation="nonnegative") for g, _ in inequalities],
                   equalities=[poly(h) for h, _ in equalities])
    witness = dict(kind="lower", value="0", remainder=list(map(poly, rem)),
                   inequalityMultipliers=[list(map(poly, fs)) for _, fs in inequalities],
                   equalityMultipliers=[poly(d) for _, d in equalities])
    data = json.dumps(dict(problem=problem, witness=witness))
    print(name, subprocess.check_output(["node", "--input-type=module", "-e", js],
                                        cwd=Path(sys.argv[1]).resolve(),
                                        input=data, text=True).strip())


if __name__ == "__main__":
    t, q, x, y, u, v = sp.symbols("t q x y u v")
    R = sp.Rational
    check("peak", (t,), (2-t)*(1+t/2+7*t**2/24+3*t**3/16)-2,
          [4*t/24, 2*t/24, t/24],
          [(t, [t/6]*3), (R(1, 4)-t**2, [t/4]*3)], [])
    c = R(63, 64)*R(25, 34)**2-R(63, 10000)
    check("phase", (q, x, y, u, v), (q*x+u)**2+(q*y+v)**2-c,
          [q*x/8+8*u, q*y/8+8*v],
          [(q**2-R(25, 34)**2, [R(j, 8) for j in (7, 3, 2, 1)]),
           (R(1, 10000)-u**2-v**2, [7, 3, 2, 1])],
          [(x**2+y**2-1, R(63, 64)*q**2)])
    upper_e = sum(Fraction(1, factorial(j)) for j in range(7)) + Fraction(8, 7*factorial(7))
    if not (upper_e < Fraction(68, 25) and c > R(18, 25)**2
            and Fraction(6, 1024) + Fraction(1, 250) < Fraction(1, 100)):
        raise ArithmeticError("threshold failed")
    print("e upper", upper_e, "squared threshold", c, ">", R(18, 25)**2)

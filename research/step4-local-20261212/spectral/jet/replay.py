"""Replay the symbolic stability lemma and the actual nine-mode derivative tests.

Example: python3 -B replay.py /path/to/Encabulator /tmp/jet-records
Requires Python 3.12, SymPy, Node, Git and the inspected Encabulator checkout.
No unbounded sign is assumed or tested here.
"""
import json
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import subprocess
import sys
import sympy as sy

REV="e4eb516643ceeae2cd2cce9cced053bfd22baafe"
E=Path(sys.argv[1]).resolve()
OUT=Path(sys.argv[2]).resolve()
OUT.mkdir(parents=True,exist_ok=True)


def check(test):
    if not test:
        raise ArithmeticError("jet check failed")


def call(argv, negative=False):
    p=subprocess.run(argv,cwd=E,capture_output=True,text=True)
    if (p.returncode==0)==negative:
        raise RuntimeError(str(argv[:3])+': '+p.stderr[-500:])
    return p


def wire(value):
    return json.dumps(value,ensure_ascii=False,indent=2,sort_keys=True)+"\n"


def save(name,value):
    p=OUT/name
    p.write_text(wire(value))
    return str(p)


def range_guards():
    # Bound exp(x) by a positive series and a geometric tail.
    def exp_pair(x):
        x=Q(x)
        check(0<=x<=35)
        s=t=Q(1)
        for k in range(1,151):
            t=t*x/k
            s+=t
        return s,s+t*x/151/(1-x/152)
    H=3*10**12
    hi=Q('267.11')
    check(exp_pair('3.68')[1]<40<exp_pair('3.69')[0])
    check(exp_pair(hi/116)[0]>10)
    check(exp_pair(29)[1]<H*Q('3.68')/Q('2.32'))
    check(exp_pair(29)[0]>H)
    check(exp_pair(34)[0]>H*hi/Q('2.32'))
    check(exp_pair(Q('.501')*hi/4)[1]<H*hi/Q('2.32'))
    check(exp_pair(14)[0]>8*100*1024 and exp_pair(2)[0]>4)
    check((2*Q(22,7)/exp_pair(1)[0])**2<Q('2.32')**2*(1-Q(4,H*H)))
    check(444+90+60*exp_pair(15)[1]<exp_pair(30)[0]/1000)
    print("Finite analytic range guards verified through L = 10^116.")


def symbolic():
    variables=sy.symbols("x y a b u v")
    x,y,a,b,u,v=variables
    C=a*x-b*y
    S=a*y+b*x
    D=x*((a*a-b*b)*x-2*a*b*y+b*b*v)-(C+b*b*u)**2
    q=sy.Rational
    def poly(t):
        return [dict(exponents=list(e),coefficient=str(c))
                for e,c in sorted(sy.Poly(t,*variables).terms()) if c]
    target=-D-b*b/2
    eq=[x*x+y*y-1,a*a+b*b-1]
    ge=[q(1,64)-u*u,q(1,64)-v*v]
    fs=[b*(2*u+C/2), b*(2*v-x/4), b**2*u, b*S/2,b*y/4,b/4]
    em=[q(11,16)*b*b,-b*b*(x*x+y*y)/4]
    check(sy.expand(target-sum(g*g for g in fs)-4*b*b*sum(ge)
                    -sum(f*h for f,h in zip(eq,em)))==0)
    problem=dict(variables=6,objective=poly(target),
                 inequalities=[dict(polynomial=poly(g),relation='nonnegative') for g in ge],
                 equalities=list(map(poly,eq)))
    witness=dict(kind="lower",value="0",remainder=list(map(poly,fs)),
                 inequalityMultipliers=[[poly(2*b)],[poly(2*b)]],
                 equalityMultipliers=list(map(poly,em)))
    goal=save("stability.json",dict(problem=problem,witness=witness))
    script=r"""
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
for (const k of ["equalityMultipliers","inequalityMultipliers"]) {
  for (let i=0;i<2;i++) {
    assert.equal(verify(p,{...w,[k]:w[k].map((r,j)=>i===j?[]:r)}),false);
  }
}
console.log("Universal stability inequality verified. 12 modified certificates rejected.");
"""
    print(call(["node","--input-type=module","-e",script,goal]).stdout.strip(),flush=True)


def positive(name,X):
    # For any real symmetric matrix in X, subtract a rational diagonal
    # allowance for the full radius row sums before proving positivity.
    n=len(X)
    mid=[[sum(x.endpoints())/2 for x in row] for row in X]
    rad=[[Q(x.hi-x.lo,2*ws.SCALE) for x in row] for row in X]
    check(all(mid[i][j]==mid[j][i] and rad[i][j]==rad[j][i]
              for i in range(n) for j in range(n)))
    low=[[str(x-(sum(rad[i]) if j==i else 0)) for j,x in enumerate(row)]
         for i,row in enumerate(mid)]
    goal=dict(type="positiveDefinite",matrix=low)
    src=save(name+".input.json",dict(matrix=low))
    desired=save(name+".goal.json",goal)
    cli=["node","companions/proof-runtime/cli.mjs"]
    proof=call(cli+["plan","positive-definite",src]).stdout
    check(json.loads(proof)["statement"]==goal)
    p=OUT/(name+".proof.json")
    p.write_text(proof)
    result=json.loads(call(cli+["admit",str(p),desired]).stdout)
    check(result["status"]=="established")
    save(name+".admission.json",result)
    other=json.loads(wire(goal))
    other["matrix"][0][0]=str(Q(other["matrix"][0][0])+1)
    wrong=save(name+".changed.json",other)
    failure=call(cli+["admit",str(p),wrong],True)
    check('reject' in (failure.stdout+failure.stderr).lower())
    for flags in (["-B"],["-OB"]):
        py=[sys.executable,*flags,"verification/check_proof_v1.py",str(p)]
        check(call(py+[desired]).stdout==wire(goal))
        check("independently supplied goal differs" in call(py+[wrong],True).stderr)
    print(name,"positive definite, 3 checks, 3 rejections")


def finite():
    goal,=ws.samples()
    answer=ws.verify(goal,ws.propose(goal))
    check(answer["status"]=="established" and answer["indices"]==list(range(-4,5)))
    save("source.json",answer)
    def pair(t):
        return ws.Interval(*(int(Q(v)*ws.SCALE) for v in t))
    H=[[pair(e) for e in row] for row in answer['matrix']]
    for i,row in enumerate(H):
        for j,h in enumerate(row):
            check(h.endpoints()==tuple(map(Q,answer["matrix"][i][j])))
    L=Q(49,4)
    for k in (4,5):
        h=L/k
        lo=sum(h**r/factorial(r) for r in range(50))
        hi=lo+h**50/factorial(50)/(1-h/51)
        check((lo>L if k==4 else hi<L))
    # For j even/odd, the global i^j cancels in a diagonal pairing.
    U=[]
    for j in range(5):
        row=[]
        for m in range(-4,5):
            omega=2*ws.PI*m/L
            t=-(omega*omega+Q(1,4))*Q((-1)**abs(m)*comb(8,4+m),256)
            for _ in range(j):
                t=t*omega
            row.append(t)
        U.append(row)
    def pair_form(r,s):
        return sum(U[r][i]*U[s][j]*H[i][j] for i in range(9)
                   for j in range(9))*L
    energies=[pair_form(j,j) for j in range(5)]
    def enc(x):
        return list(map(str,x.endpoints()))
    vals=[]
    for j in range(3):
        a,b,c=energies[j:j+3]
        cross=-pair_form(j,j+2)
        check((cross+b).lo<=0<=(cross+b).hi)
        det=a*c-b*b
        check(det.lo>0)
        lo,hi=[('5.66521e-30','5.66522e-30'),('8.57859e-25','8.57860e-25'),
               ('1.48509e-19','1.48510e-19')][j]
        check(Q(lo)<det.endpoints()[0]<=det.endpoints()[1]<Q(hi))
        vals.append(enc(det))
        print("D",j,*[format(float(k),".13g") for k in det.endpoints()])
        positive("pair"+str(j),[[a,-b],[-b,c]])
    save("intervals.json",dict(energy=list(map(enc,energies)),determinant=vals))


check(call(["git","rev-parse","HEAD"]).stdout.strip()==REV)
check(call(["git","diff","--quiet","HEAD"]).returncode==0)
range_guards()
symbolic()
sys.path.insert(0,str(E/"companions/discovery/analysis"))
import weil_source as ws
finite()

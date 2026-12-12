"""Verify the worst signed cost at every sampled square, including the error budget.
Run sample.py first to supply the independent outward intervals. The LP does not
prove the analytic derivation of those intervals. Python 3.12 and Node 24.
"""
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
from math import comb, factorial, isqrt
from pathlib import Path
import subprocess
import sys

REV = "bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"


def check(ok):
    if not ok:
        raise ArithmeticError("invalid input for contour replay")


def ceil(x):
    return -(-x.numerator // x.denominator)


def upper(row):
    L, K = Q(row["L"]), row["K"]
    check(row["unit"]=="1e-25" and len(row["sample"])==row["J"]+1)
    w = Q(44,7)/L
    costs = []
    for j,(lo,hi) in enumerate(row["sample"]):
        check(lo <= hi)
        norm = L*sum(Q(comb(2*K,K+l)**2, 2**(4*K))*(Q(1,4)+(w*l)**2)**2
                     * (w*l)**(2*j) * (1 if l==0 else 2) for l in range(K+1))
        cost = (7*norm + 2*Q(hi,10**25))/L
        costs.append(Q(ceil(cost*10**18),10**18))
    return costs


def residual_budget(L,K,j,b):
    # First cell count passing the paired-residual estimate at allowance 1.
    # This certifies the approximation allowance, not the signed score.
    omega=Q(44*K,7)/L
    r=2*K-j-2
    require0=Q(4*b*b*(2*(1+b))**2*(1+b)**4)*L*(omega**2+Q(1,4))**2
    require0*=omega**(2*j)*Q(68,25)**ceil((Q(1,2)+Q(1,b))*L)
    top=require0*((omega*L)**r/factorial(r))**2
    m=1
    while top>m**(2*r):
        m*=2
    lo=0
    while m-lo>1:
        mid=(m+lo)//2
        if top>mid**(2*r):
            lo=mid
        else:
            m=mid
    check((m-1)**(2*r)<top<=m**(2*r))
    return m, r*m


def main():
    root,src,ref,out=[Path(x).resolve() for x in sys.argv[1:]]
    check(subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()==REV)
    subprocess.run(["git","diff","--quiet","HEAD"],cwd=root,check=True)
    spec=importlib.util.spec_from_file_location('z23',root/'verification/replay_zeta23.py')
    v=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    out.mkdir(parents=True,exist_ok=False)
    rows=[json.loads(line) for line in src.read_text().splitlines()]
    check([r['L'] for r in rows]==['49/4','16','25','36','49','64','100','144','256','400'])
    actual=[int(line.split()[6]) for line in ref.read_text().splitlines()
            if line and line.split()[0] in ('0','1','2','3','4') and len(line.split())==8]
    check(len(actual)==5)
    for (lo,hi),z in zip(rows[0]['sample'],actual,strict=True):
        check(lo<=z*10<=(z+1)*10<=hi)
    print("All five independent C intervals contained at 49/4.")
    print("L  K  probes  nonnegative-frequency-nodes  worst-j  upper-on-minus-u/L  max-cells-for-1  max-variables-per-trial")
    wire=hashlib.sha256()
    for row in rows[1:]:
        L=int(row['L'])
        n=isqrt(L)
        check(n*n==L and n==row['J']+1)
        costs=upper(row)
        idx=costs.index(max(costs))
        check(max(costs)<=Q(3,8))
        expected=v.goal([-x for x in costs],[["1"]*n],["1"],
                        [int(k==idx) for k in range(n)],-costs[idx])
        wire.update(v.replay(out/f"L{L}",expected,None,None))
        budgets=[residual_budget(L,row['K'],j,row['b']) for j in range(n)]
        print(L,row['K'],n,row['nodes'],idx,str(Q(ceil(costs[idx]*10**7),10**7)),
              max(x[0] for x in budgets),max(x[1] for x in budgets))
    print("9 exact simplex maxima, 27 admissions, 27 changed goals rejected.")
    print("Proof concatenation SHA256",wire.hexdigest())
    print("Total square probes",sum(r["J"]+1 for r in rows[1:]))
    print("Total nonnegative-frequency nodes on squares",sum(r["nodes"] for r in rows[1:]))


if __name__=="__main__":
    main()

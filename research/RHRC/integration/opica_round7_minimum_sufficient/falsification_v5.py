"""Exact synthetic arithmetic and finite matrix regressions, not zeta-source proofs."""
from __future__ import annotations
from fractions import Fraction as F
from math import gcd
from .policy import OPEN,read,historical_leads,policy_digest
from ..opica_round7_unified_compression.common import identity,require,digest,write

def val(a,p):
    require(type(a) is int and a!=0 and p>1,"invalid nonzero integer valuation")
    a=abs(a);v=0
    while a%p==0:a//=p;v+=1
    return v

def matmul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]
def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def shifted(a,c):
    return [[x+(c if i==j else 0) for j,x in enumerate(r)] for i,r in enumerate(a)]

def controls():
    out=[]
    def record(name,case,scope):
        out.append({"id":name,"case":case,"scope":scope,"status":"PASS_EXACT_FINITE_CONTROL",
                    "actual_zeta_counterexample":False,"claims":OPEN})
    # R004: same nonzero commutator; positive definite vs negative definite.
    d=[[0,0],[0,1]];a=[[2,1],[1,2]];b=shifted(a,-4)
    require(sub(matmul(d,a),matmul(a,d))==sub(matmul(d,b),matmul(b,d))==[[0,-1],[1,0]],
            "scalar-shift commutator control differs")
    require(a[0][0]>0 and b[0][0]<0 and a[0][0]*a[1][1]-a[0][1]**2==b[0][0]*b[1][1]-b[0][1]**2==3,
            "scalar-shift inertia control differs")
    record("SCALAR_SHIFT",{"D":d,"positive":a,"negative":b,"determinants":[3,3]},
           "Nonzero commutator does not determine the absolute spectral zero level.")
    # Exact signed cancellation versus positive-part energy.
    u=[1,-1];require(sum(u)==0 and sum(max(x,0)**2 for x in u)==1,"signed control differs")
    record("SIGNED_CANCELLATION",{"values":u,"sum":0,"positive_square_sum":1},
           "Finite signed cancellation is not a positive-energy bound; no polar realization.")
    # Coarse q=5 trace bound has the historically recorded exact collision.
    q=5;z=F(-1);t=F(-21,5)
    require(t==z/q+1+q/z and q*t==-21 and (abs(t)-2)**2<q,"rank-three coarse collision differs")
    record("RANK3_COLLISION",{"q":q,"e":1,"z":str(z),"trace":str(t),"scaled_trace":-21},
           "Collision under coarse scalar trace data, not an automorphic realization.")
    checks=0
    for a0 in range(1,81):
        for b0 in range(1,81):
            g=gcd(a0,b0);D=g*2**(val(b0,2)-val(g,2))*3**(val(a0,3)-val(g,3))
            require(a0*b0%D==0,"common integer divisibility differs")
            for l in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
                wanted=val(b0,l) if l==2 else val(a0,l) if l==3 else min(val(a0,l),val(b0,l))
                require(val(D,l)==wanted,"gcd edge valuation differs")
                checks+=1
    record("GCD_EDGE",{"auxiliary_primes":[2,3],"a_b_range":[1,80],"valuation_checks":checks},
           "Exact bounded integer envelope replay; not a cohomology valuation theorem.")
    x=F(1024);y=1/x
    require(x*y==1 and x>1000,"fixed product spread differs")
    record("MEAN_SPREAD",{"lengths":[str(x),str(y)],"product":"1"},
           "Unit product does not bound maximum length, hence not maximum logarithmic slope.")
    # Exact coordinate neutralization: one negative direction may disappear.
    one=[-1,2,3];two=[-2,-1,3]
    require(min(one[1:])>0 and min(two[1:])<0,"neutral restriction control differs")
    record("POLE_NEUTRAL",{"full_one":one,"full_two":two,"neutral_coordinates":[1,2]},
           "Coordinate kernel can erase one but not both of two diagonal negative directions.")
    # This is a finite Galerkin/range counterexample, not the native source.
    v=[0,1];projection=[0,0];res=[a-b for a,b in zip(v,projection)]
    require(sum(x*x for x in res)==1,"nonzero residual control differs")
    record("FINITE_LIMIT",{"target":v,"trial_subspace":"span(e1)","fixed_residual":res},
           "Constant positive Gram projection sequence can converge with nonzero residual.")
    # Schur complement includes the direct shell term, not merely the inverse term.
    require(F(-1)-F(0)**2/F(1)==-1,"Schur direct complement differs")
    record("SCHUR_LOSS",{"predecessor":1,"coupling":0,"shell":-1,"schur":-1},
           "Zero inverse correction does not control direct complement.")
    # B013 polynomial extraction control: exact Vandermonde determinant on
    # distinct powers of lambda, with a collision after dropping the premise.
    xs=[F(2)**b for b in range(3)]
    product=(xs[1]-xs[0])*(xs[2]-xs[0])*(xs[2]-xs[1])
    collision=[F(-1)**b for b in range(3)]
    require(product==6 and len(set(xs))==3 and len(set(collision))<3,"Vandermonde control differs")
    record("B013_VANDERMONDE",{"lambda":"2","sample_powers":[str(x) for x in xs],"determinant":str(product),
           "excluded_lambda":"-1","excluded_powers":[str(x) for x in collision]},
           "Finite distinct-power interpolation check, not local-global compatibility.")
    return out

def report():
    wanted={x["control"] for x in historical_leads()}|{c for t in read("INTERFACE_TEMPLATES.json")["templates"] for c in t["controls"]}
    rows=controls()
    ids={x["id"] for x in rows}
    return {"schema":"OPICA_MSM_FALSIFICATION_PREFLIGHT_V5",**identity(),"policy_sha256":policy_digest(),
            "records":rows,"records_sha256":digest(rows),"registered_controls":sorted(wanted),
            "without_exact_named_finite_fixture":sorted(wanted-ids),
            "full_source_matched_control_acceptance":False,
            "authority":"FINITE_REGRESSION_ONLY_NOT_SOURCE_MATCHED_CAMPAIGN","claims":OPEN}

if __name__=="__main__":
    import argparse
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);a=p.parse_args();write(a.out,report())

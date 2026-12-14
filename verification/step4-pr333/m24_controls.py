"""M24 exact finite controls. Not actual arithmetic estimates or a Lean proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import json
from sympy import Matrix, eye, zeros, Rational, I, conjugate, simplify

counts=Counter()
def ck(name, result):
    if not bool(result):
        raise ValueError(f'{name} failed: {counts[name]+1}')
    counts[name]+=1

def basis(A):
    cols=A.columnspace()
    return Matrix.hstack(*cols) if cols else zeros(A.rows,0)
def proj(A):
    A=basis(A)
    return A*(A.H*A).inv()*A.H if A.cols else zeros(A.rows,A.rows)
def sqnorm(A):
    return simplify((A.H*A).trace())
def gram(A):
    return A.H*A
def scalar_le_root(x, rad):
    # x <= sqrt(rad), without a floating-point root.
    return bool(x<=0 or x*x<=rad)

def gain(A,Fbasis):
    return Matrix.hstack(Fbasis,A).rank()-Fbasis.cols

def v_p(n,p):
    n=abs(int(n)); k=0
    if n==0: raise ValueError('zero has infinite valuation')
    while n%p==0:
        n//=p;k+=1
    return k
rng=Random(20261202)
# Actual finite unitary group: cyclic shifts of the good W coordinates,
# independently multiplied by a sign on the remaining coordinate.
# Small exact perturbations ensure F1-F3, not just arbitrary moment fixtures.
for b,d in product((1000,1001,2500),range(1,6)):
    e=Rational(1,b**4)
    W=eye(d+1)[:,:d]; R=proj(W); bad=eye(d+1)-R
    for c in range(1,d+1):
      for direction in (-1,0,1):
        P=zeros(d+1,c)
        for j in range(c):
            P[j,j]=1+direction*e/16
            P[d,j]=Rational((-1)**j,10*b*b)
        A=gram(P)-eye(c)
        # Entrywise l1 is a rigorous upper for the sum of column l2 norms.
        ed=sum(abs(x) for x in A)
        ck('normalized_gram_fixture',ed<=e*c)
        ck('total_mass_lower',sqnorm(P)>=c-e*c)
        ck('total_mass_upper',sqnorm(P)<=c+e*c)
        ck('actual_bad_mass',sqnorm(bad*P)<=4*e*c)
        Ps=[]
        for shift,sign in product(range(d),(-1,1)):
            U=zeros(d+1,d+1)
            for i in range(d): U[(i+shift)%d,i]=1
            U[d,d]=sign
            ck('unitary_group_action',U.H*U==eye(d+1))
            ck('central_good_projector',U*R==R*U)
            Ps.append(U*P)
        C0=sum((X*X.H for X in Ps),zeros(d+1,d+1))/len(Ps)
        ck('positive_type_energy_identity',sqnorm(C0)==sum((sqnorm(X.H*Y) for X in Ps for Y in Ps),0)/len(Ps)**2)
        ck('second_moment_fixture',sqnorm(C0)<=(1+9*e)*c*c/d)
        ck('uncompressed_centered_variance',sqnorm(C0-R*Rational(c,d))<=19*e*c*c/d)
        ck('stronger_positive_dimension_ratio',(1-5*e)*c<=d)
        # Arbitrary nested subspaces, incl. zero and whole W.
        for f in range(d+1):
            Y=basis(Matrix(d,f,lambda i,j: int(i==j)+Rational(rng.randint(-1,1),7)))
            F0=W*Y
            K=proj(F0); t=d-F0.cols
            ck('nested_dyad_pair',(R*K).trace()==F0.cols)
            ck('nested_missing_dyad_norm',sqnorm(R-K)==t)
            mean_missing=((R-K)*C0).trace()
            ck('centered_missing_mass',scalar_le_root(t-Rational(d,c)*mean_missing,19*e*d*t))
            for X in Ps:
                ck('gram_invariant',gram(X)==gram(P))
                WQ=R*X
                g=gain(WQ,F0)
                pre=c-g
                fmass=(K*X*X.H).trace();wmass=(R*X*X.H).trace();bmass=sqnorm(bad*X)
                ck('exact_quotient_rank',g==(eye(d+1)-K).__mul__(WQ).rank())
                ck('projection_mass_partition',wmass+bmass==sqnorm(X))
                ck('source_preimage_inequality',pre-e*c-bmass<=fmass)
                ck('two_charge_bound',g>=wmass-fmass-2*e*c)
            maxg=max(gain(R*X,F0) for X in Ps)
            ck('actual_max_preimage_gain',scalar_le_root(t-2*e*d-Rational(d,c)*maxg,19*e*d*t))
            ck('paid_gain_with_margin',maxg>=Rational(19,20)*Rational(c,d)*(t-103*e*d))
# Arbitrary nonorthogonal ramifying maps and nonzero scalar normalization.
# Complex rational examples ensure adjoint is not silently transpose.
for d,c in product(range(1,5),range(1,5)):
    for _ in range(12):
        A=Matrix(d,c,lambda i,j: Rational(rng.randint(-3,3),3)+I*Rational(rng.randint(-1,1),5))
        F0=basis(Matrix(d,rng.randrange(d+1),lambda i,j:rng.randint(-2,2)))
        T=Matrix(c,c,lambda i,j:rng.randint(-2,2))
        if rng.randrange(2): T[:,0]=zeros(c,1)
        C=basis(T); r=c-C.cols
        q=Rational(3,5)+I*Rational(1,7)
        X=q*A*C
        ck('literal_scaled_ramified_range',basis(Matrix.hstack(X,A*T)).cols==X.rank()==(A*T).rank())
        ck('actual_ramifying_rank_loss',gain(A*T,F0)>=gain(A,F0)-r)
        ck('actual_quotient_rank_identity',gain(X,F0)==(eye(d)-proj(F0)).__mul__(X).rank())
        ck('conjugate_gram_hermitian',gram(X).H==gram(X))
# Source scale and Young-margin accounting, exact rational endpoint checks.
for b,d,cfrac,tfrac in product((1000,1001,10**4,10**6),(1,17,10**9),(F(1,20),F(1),F(2)),(F(0),F(1,10**12),F(1,10**6),F(1,5),F(1))):
    e=F(1,b**4);c=F(d)*cfrac;t=F(d)*tfrac
    f=F(b,1000);N=1+b**9
    r=f*c/(N-1)
    ck('true_ramification_loss',r<=F(c,1000*b**8))
    ck('ramification_paid_margin',r<=e*c/1000)
    root_upper=t/20+95*e*d
    ck('young_root_bound',root_upper>=0 and root_upper**2>=19*e*d*t)
    ck('unchanged_M23_gain',t-root_upper-(2+F(1,1000))*e*d>=F(19,20)*(t-103*e*d))
    ck('old_exact_near_span',104*e<=F(4,b*b))
# Exact rational normalization, floor/ceil signs, and uniform p-adic exponent.
primes=(2,3,5,7)
for _ in range(512):
    loss=[F(rng.randrange(0,51),rng.randrange(1,8)) for _ in primes]
    gains=[F(rng.randrange(0,101),rng.randrange(1,8)) if rng.randrange(2) else F(0) for _ in primes]
    exps=[(a-b).__floor__() for a,b in zip(loss,gains)]
    q=F(1)
    for p,k in zip(primes,exps): q*=F(p)**k
    ck('rational_normalization_nonzero',q>0)
    for p,a,b,k in zip(primes,loss,gains,exps):
        beta=(b-a).__ceil__()
        ck('exact_floor_ceil_sign',k==-beta)
        ck('strict_local_valuation_hypothesis',beta<b-a+1)
        ck('archimedean_gain_cancellation',k+b<=a)
        ck('simultaneous_rational_local_exponent',v_p(q.numerator,p)-v_p(q.denominator,p)==k)
# Common selected family exact Gram diagonal and basis membership, incl empty.
for d,c,k in product(range(1,5),range(1,4),range(4)):
    X=Matrix(d,c*k,lambda i,j:rng.randint(-2,2));Y=basis(X)
    ck('actual_selected_family_basis',Y.rank()==X.rank()==Y.cols)
    ck('selected_family_no_redraw',Matrix.hstack(Y,X).rank()==Y.cols)
    G=gram(Y)
    diagprod=1
    for j in range(Y.cols):diagprod*=G[j,j]
    ck('uniform_gram_Hadamard',0<=G.det()<=diagprod)
print(json.dumps({'classification':'synthetic_exact_rational_controls_not_proof','proof_authority':False,'status':'PASS','checks':sum(counts.values()),'counts':dict(sorted(counts.items()))},sort_keys=True))

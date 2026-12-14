"""M25 exact finite controls. Not Lean replay or an analytic proof.
All checks are explicit exceptions, including under python -O.
The local prime models use Q or Q(i) matrices, not the actual Cp source.
"""
from collections import Counter
from fractions import Fraction as F
import itertools
import json
import random
import sympy as sp

rng = random.Random(253333)
counts = Counter()

def check(name, condition):
    if condition is not True and condition != sp.true:
        raise ValueError(f'{name}: {condition!r}')
    counts[name] += 1

def det(M):
    return sp.expand(M.det())

def real_nonneg(x):
    x = sp.expand(x)
    return sp.im(x) == 0 and bool(sp.re(x) >= 0)

def random_gaussian():
    return sp.Rational(rng.randint(-3,3),rng.randint(1,4)) + sp.I*sp.Rational(rng.randint(-2,2),rng.randint(1,3))

def schur_fixtures():
    # Weighted, complex rational Gram matrices. Singular prefixes and both
    # empty block cases are included explicitly. No float or approximate norm.
    for n,k,case in itertools.product(range(4), range(4), range(6)):
        d = max(1,n+k+1)
        X = sp.Matrix(d,n+k,lambda i,j: random_gaussian())
        if n and case == 0:
            X[:,0] = sp.zeros(d,1)
        if n >= 2 and case == 1:
            X[:,1] = X[:,0]
        if k and case == 2:
            X[:,n] = sp.zeros(d,1)
        if n and k and case == 3:
            X[:,n] = X[:,0]
        W = sp.diag(*[sp.Rational(rng.randint(1,4),rng.randint(1,4)) for i in range(d)])
        G = (X.conjugate().T*W*X).applyfunc(sp.expand)
        A,B,C = G[:n,:n],G[:n,n:],G[n:,n:]
        a,g,c = det(A),det(G),det(C)
        check('actual_gram_hermitian', G == G.conjugate().T)
        check('gram_determinants_nonnegative', all(real_nonneg(x) for x in (a,c,g)))
        diag = [sp.re(C[i,i]) for i in range(k)]
        cap = max([sp.Rational(1),*diag])
        check('complement_hadamard', bool(c <= sp.prod(diag) <= cap**k))
        check('fischer_full_gram', bool(g <= a*c))
        if a == 0:
            check('singular_prefix_full_zero', g == 0)
            continue
        S=(C-B.conjugate().T*A.inv()*B).applyfunc(sp.expand)
        s=det(S)
        check('schur_exact_block_det', sp.expand(g-a*s)==0)
        check('schur_paid_by_actual_prefix', real_nonneg(s) and bool(s <= cap**k))
        check('schur_le_complement_det', bool(s <= c))
        check('actual_prefix_cancellation', bool(g <= a*cap**k) and bool(s <= cap**k))
        if n == 0:
            check('empty_prefix', a == 1 and S == C)
        if k == 0:
            check('empty_complement', s == 1 and g == a)
    # Tiny prefix: dividing the full bound by a PREFIX UPPER is invalid.
    A,C = F(1,100),F(100)
    full_upper,prefix_upper = F(1),F(1)
    check('upper_bound_division_falsifier', A*C <= full_upper and A <= prefix_upper and C > full_upper/prefix_upper)


def v_p(x,p):
    x = F(x)
    if not x:
        raise ValueError('zero has infinite valuation; not used for det here')
    a,b=abs(x.numerator),x.denominator
    v=0
    while a%p==0: a//=p; v+=1
    while b%p==0: b//=p; v-=1
    return v

def integral(x,p):
    return x==0 or v_p(x,p)>=0

def local_blocks():
    # Same rational rows, different allowed prefix recombinations for the
    # two local pairing sides. Synthetic local model; not a Cp embedding.
    for p,n,k,trial in itertools.product((2,3,5,7,11),range(4),range(4),range(4)):
        d=max(1,n+k)
        a=[rng.randrange(4) for _ in range(n)]
        b=rng.randrange(4)
        Y=sp.Matrix(n+k,d,lambda i,j: sp.Rational(int(i==j),p**(a[i] if i<n else b)))
        def prefix_matrix():
            T=sp.eye(n)
            for i in range(n):
                for j in range(i+1,n): T[i,j]=rng.randrange(-3,4)
            D=sp.diag(*[p**(u+rng.randrange(3)) for u in a]) if n else sp.zeros(0,0)
            # T on the left preserves integrality of D*Y.
            return T*D
        U,V=prefix_matrix(),prefix_matrix()
        gamma=p**b
        M,N=sp.diag(U,gamma*sp.eye(k)),sp.diag(V,gamma*sp.eye(k))
        dM,dN=det(M),det(N)
        check('local_same_family_block_det_left', dM==det(U)*gamma**k)
        check('local_same_family_block_det_right', dN==det(V)*gamma**k)
        check('local_exact_valuation_left', v_p(dM,p)==v_p(det(U),p)+k*b)
        check('local_exact_valuation_right', v_p(dN,p)==v_p(det(V),p)+k*b)
        MY,NY=M*Y,N*Y
        check('local_integral_recombined_rows_left', all(integral(x,p) for x in MY))
        check('local_integral_recombined_rows_right', all(integral(x,p) for x in NY))
        P=NY*MY.T
        check('local_integral_cross_pairings', all(integral(x,p) for x in P))
        # Cross pairing of the two independently recombined versions of the
        # same row family has the product determinant formula, including 0x0.
        check('local_cross_det_identity', det(P)==dN*det(Y*Y.T)*dM)
        check('local_cross_det_integral', integral(det(P),p))


def scalar_budgets():
    # Deliberately use the worst permissible defect price, not the smaller
    # actual Schur price. Real dimensions/ceil budgets here are rational
    # controls of the scalar lemma, not a population of actual arithmetic D.
    for b,ell,d,cfrac,budget,frac,hsgn,pfrac in itertools.product(
        (1000,1001,2048),(64,65,128),(1,10**12), (F(1,3),F(1),F(2)),
        (F(1,64),F(1),F(100)),(F(0),F(1,3),F(1)),(-1,0,1),(F(0),F(1,2),F(1))):
        b,ell,d,budget = map(F,(b,ell,d,budget))
        L=ell*budget
        if L<1: continue
        c=cfrac*d
        k=frac*104*d/b**4
        n=d-k
        # use the full permitted translate/index bound
        qc=F(80,19)*d*ell+c
        delta=qc*budget
        H=hsgn*b**3
        K=b**3/4
        # Q+kg=paid, split into nonnegative price terms
        paid=pfrac*k*K
        Q=paid/2; g=paid/(2*k) if k else F(0)
        worst=(2*d+n)*L+2*delta+k*(K-H)
        Jstar=(2*d+n)*L+2*delta+Q+k*g-k*H
        check('rank_positive', n>0)
        check('actual_price_within_defect', Q+k*g <= k*K)
        check('worst_case_dominates_quotient', Jstar <= worst)
        check('worst_case_twelve', worst <= 12*n*L)
        check('worst_case_star', worst <= n*ell*L)
        # Algebraic equality at extremal mr allowed by the actual comparison.
        mr=Jstar/n
        V=n*(H-mr+L)
        check('paired_height_cancel_exact', d*(H-2*L)==V+2*delta+Q+k*g)
        check('strong_remainder_upper', mr<=12*L<=ell*L)
        check('index_counted_once', (2*d+n)*L+(2*delta)+Q+k*g-k*H==Jstar)
    check('small_price_not_worst_price_falsifier', 9+0<=10 and not 9+2<=10)
    # Exact old long, including zero dimension (no division by d or n).
    for b,d,frac,L in itertools.product((1000,1024,5000),(0,1,100,10**10),
                                        (F(0),F(1,2),F(1)),(F(1),F(2))):
        b,d=F(b),F(d);L=L*b
        k=frac*4*d/b**2
        check('exact_old_long_defect_paid', k*b**3/4<=d*b<=d*L)

def generator_price():
    # Exact rational controls of the sufficient algebraic inequalities,
    # not a finite simulation of the enormous admissible logarithmic scales.
    for root,px,pg,pv in itertools.product((F(317,10),F(32),F(64),F(100),F(10**6)),
            (F(0),F(1,2),F(1)),(F(0),F(1,2),F(1)),(F(0),F(1,2),F(1))):
        b=root*root
        x99=px*b
        g=pg*240*b
        x1sq=pv*root
        beta=x99+x1sq*b*b
        check('source_scale_sufficient_root_margin', 16<=root and 1000<=b)
        check('source_scale_sufficient_small_terms', x99+g<=241*b<=b**3/16)
        check('source_scale_sufficient_large_term', x1sq*b*b<=b**3/16)
        check('stronger_generator_price', beta+g<=b**3/8<=b**3/4)

schur_fixtures()
local_blocks()
scalar_budgets()
generator_price()
print(json.dumps({'classification':'synthetic_exact_finite_controls_not_proof',
                  'checks':sum(counts.values()),'counts':dict(sorted(counts.items())),
                  'proof_authority':False,'status':'PASS'},sort_keys=True,indent=2))

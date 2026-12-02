"""Exact rational finite regression of M23; no analytic/source proof authority."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from random import Random
import json
from sympy import Matrix, eye, zeros

counts = Counter()
def check(name, condition):
    if not condition:
        raise ValueError(f'{name} failed at case {counts[name]+1}')
    counts[name] += 1

def proj(X):
    if X.cols == 0:
        return zeros(X.rows)
    return X*(X.T*X).inv()*X.T

def col_l1(A):
    return sum(abs(x) for x in A)

rng=Random(20261202)
# Actual rational finite source-shape maps: exact rank, orthogonal projections,
# ramified subspace with known codimension, no spectral/rank heuristic.
for c,d in product(range(1,5),range(1,5)):
    for _ in range(12):
        P=Matrix(d,c,lambda i,j:F(rng.randint(-3,3),rng.choice((1,2,3))))
        w=rng.randrange(d+1)
        X=Matrix(d,w,lambda i,j:rng.randint(-2,2))
        J=proj(Matrix.hstack(*X.columnspace()) if X.rank() else zeros(d,0))
        r=rng.randrange(c+1)
        # Arbitrary rational ramified subspace of rank c-r.
        z=Matrix(c,c-r,lambda i,j: F(int(i==j))+F(rng.randint(-1,1),5))
        E=Matrix.hstack(*z.columnspace()) if z.rank() else zeros(c,0)
        r=c-E.cols
        A=P.T*P-eye(c)
        # sum of column l1 norms is a certified upper bound on the actual
        # sum of Euclidean column norms. No irrational approximations used.
        defect=col_l1(A)
        Y=J*P
        K=eye(c)-proj(Matrix.hstack(*Y.nullspace()) if Y.nullspace() else zeros(c,0))
        trace=(Y.T*Y).trace()
        paid=(K*P.T*P*K).trace()
        check('projector_hermitian_idempotent',J.T==J and J*J==J and K*K==K and K.T==K)
        check('kernel_support',Y*K==Y and K.rank()==Y.rank())
        check('one_gram_charge',paid<=Y.rank()+defect)
        check('compressed_trace',trace<=paid)
        check('ramified_rank_loss',(Y*E).rank()+r>=Y.rank())
        check('joint_paid_rank',trace<= (Y*E).rank()+r+defect)
        check('trace_bound_on_arbitrary_projection',abs((K*A).trace())<=defect)
# A sharp exact example for paying ramification only once.
for c in range(1,13):
    for r in range(c+1):
        P=eye(c); E=eye(c)[:,:c-r]
        check('zero_gram_defect_exact_rank', (P*E).rank()+r==c)
# Exact Young margin for both operating points and broad scales.
for b,d,t_fraction in product((1000,1001,2000,10000,10**6), (1,7,10**5,10**15), (F(0),F(1,10**14),F(1,10**10),F(1,100),F(1,2),F(1))):
    e=F(1,b**4); t=d*t_fraction; rad=19*e*d*t
    for a,h in ((F(3,4),28),(F(19,20),103)):
        young=(1-a)*t+19*e*d/(4*(1-a))
        check('young_squared_bound',young>=0 and young**2>=rad)
        check('paid_deficit_margin',t-young-2*e*d>=a*(t-h*e*d))
        check('gain_factor_at_most_one',a<=1-6*e)
        check('original_near_span',F(h+1,b**4)<=F(4,b**2))
# Full scalar variance calculation with feasible scalar inputs; exact identity
# of the centered budget using all endpoints, no random square-root estimates.
for b,c,d,slack in product((1000,1001,2000,10000), (1,2,10,10**8), (1,2,7,10**8), (F(0),F(1,2),F(1))):
    e=F(1,b**4); trace=(1-5*e)*c+slack*5*e*c
    bound=(1+9*e)*F(c*c,d)
    centered=bound-2*F(c,d)*trace+F(c*c,d)
    check('centered_variance_margin',centered<=19*e*F(c*c,d))
# Real-valued greedy theorem on every four-generator subset system over three
# points. Choose a real target and a gain factor from the actual finite system.
D=3
allsets=[frozenset(i for i in range(D) if mask>>i&1) for mask in range(1<<D)]
for family in product(allsets, repeat=4):
    total=len(set().union(*family))
    if total==0: continue
    for H in (F(total),F(total)-F(1,7)):
        mu=F(1,4)
        for q in range(5):
            chosen=set(); span=set()
            for i in range(q):
                if len(span)>=H: break
                gain,j=max((len(family[j]-span),j) for j in range(len(family)) if j not in chosen)
                check('actual_distinct_gain',gain>=mu*(H-len(span)) and j not in chosen)
                chosen.add(j);span.update(family[j])
            check('real_target_greedy',len(chosen)<=q and H-len(span)<=D*(1-mu)**q)
# Worst-case conditional aggregate bounds (all same witnesses as in the
# theorem; variable fractional k is a scalar fixture, not an actual rank).
for b,ell,d,cfrac,kfrac,L,Hsign,margin in product((1000,1001,2500,10000),(64,65,100,1000),(1,10**6,10**15),(F(1,10),F(1),F(2)),(F(0),F(1,2),F(1)),(F(1),F(10)),(-1,1),(F(0),F(1))):
    c=d*cfrac;k=kfrac*F(104*d,b**4);n=d-k;budget=L/ell
    H=Hsign*b**3
    qc=F(80,19)*d*ell+c
    delta=margin*qc*budget
    price=k*F(b**3,4)
    rhs=(2*d+n)*L+2*delta+price-k*H
    check('aggregate_positive_rank',n>0)
    check('aggregate_twelve_L',rhs<=12*n*L)
    check('aggregate_star_budget',rhs<=n*ell*L)
print(json.dumps({'classification':'synthetic_exact_rational_controls_not_proof','status':'PASS','checks':sum(counts.values()),'counts':dict(sorted(counts.items())),'proof_authority':False},sort_keys=True))

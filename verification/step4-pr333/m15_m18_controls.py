#!/usr/bin/env python3
"""Exact rational model controls. NOT a kernel or arithmetic source proof."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
import json, random, sys
import sympy as sp

counts = Counter()
def ck(name, condition):
    if condition is not True and condition != True:
        raise ArithmeticError(f'{name}: failed: {condition}')
    counts[name] += 1

# M15: strict three-quarter and quarter trace-tail margins; rational squared tests.
for b in (1000, 1001, 2000, 4096, 10000, 10**8, 10**30):
    e=F(1,b**4)
    ck('three_quarter_threshold_margin', (F(1,4)-F(3,400))**2>F(19,400))
    ck('low_lifted_threshold_margin', F(4,b)+F(3,2*b*b)+F(7,10)<F(3,4))
    ck('sqrt_comparison_at_target', 19*e<=F(16,b*b)*F(2,b*b))
    ck('quartic_dimension_margin', 401*e<=F(1,100))
    ck('completion_price_at_b_min', F(401,4*b)<=F(1,8))
    ck('coarse_height_price_at_b_min', F(401,b)<=F(1,2))
    ck('joint_extra_star_price', F(401,b**3)<=F(1,16))
    for ell,d,cfrac,kfrac,budget_scale in product((F(64),F(b,2),F(b)),(1,3,101,10**6),(F(1,100),F(1,2),F(1),F(2)),(F(0),F(1,2),F(1)),(F(1),F(5),F(100))):
        c=cfrac*d; k=401*e*d*kfrac; n=d-k
        budget=budget_scale/ell; L=ell*budget
        qcost=F(16,3)*d*ell+c
        delta=qcost*budget
        H=-b**3
        K=F(b**3,4); J=F(0)
        price=k*K
        Bstar=ell*L
        Jstar=(2*d+n)*L+2*delta+price-k*H
        ck('direct_translate_budget', qcost<=10*d*ell)
        ck('positive_selected_rank', n>0)
        ck('aggregate_budget_15L', Jstar<=15*n*L)
        ck('aggregate_star_budget', Jstar<=n*Bstar)
        kmax=401*e*d
        ck('joint_defect_max_price', kmax*max(Bstar+K-H-L,0)+2*delta+J<=d*(Bstar-3*L))
        ck('joint_quotient_price', k*(Bstar-H-L)+price+2*delta<=d*(Bstar-3*L))
    for d,ratio in product((0,1,7,10**5),(F(0),F(1,2),F(1))):
        k=4*F(d,b*b)*ratio; price=k*F(b**3,4)
        ck('old_long_completion_budget', price<=d*b)

# M18: exact rational positive square-root models S; the metric is G=S^2.
# Z need not have orthonormal columns: determinant and trace corrections retain Z^T Z.
rng=random.Random(33320261202)
for dim in (2,3,4,5):
    for rank in range(1,dim+1):
        for trial in range(12):
            X=sp.Matrix(dim,dim,lambda i,j:rng.randrange(-2,3))
            S=X.T*X+sp.diag(*[rng.randrange(1,5) for i in range(dim)])
            G=S*S
            while True:
                Z=sp.Matrix(dim,rank,lambda i,j:rng.randrange(-3,4))
                if Z.rank()==rank:break
            M=Z.T*Z; A=Z.T*G*Z; C=Z.T*G.inv()*Z; B=Z.T*S*Z
            P=Z*M.inv()*Z.T; Q=S*Z*A.inv()*Z.T*S
            leakage=rank-sp.trace(P*Q)
            invprod=M.inv()*A*M.inv()*C
            detdef=invprod.det()
            cosprod=B.det()**2/(A.det()*M.det())
            trdef=sp.trace(invprod)-rank
            ck('actual_projector_identities', P*P==P and Q*Q==Q and P.T==P and Q.T==Q)
            ck('overlap_leakage_identity', sp.trace((P-Q)*(P-Q))==2*leakage and 0<=leakage<=rank)
            ck('determinant_product_lower', detdef>=1)
            ck('cosine_product_upper', 0<cosprod<=1)
            ck('relative_det_lower_cosine_product', cosprod*detdef>=1)
            ck('relative_trace_controls_leakage', leakage<=trdef)
            qrank=((sp.eye(dim)-P)*S*Z).rank()
            ck('shear_rank_leakage', leakage<=qrank)
            ck('shear_rank_projection_difference', (P-Q).rank()<=2*qrank)
            # Exact basis-invariance of the compression determinant.
            K=sp.eye(rank)
            if rank>1: K[0,rank-1]=trial+1
            ZZ=Z*K; MM=ZZ.T*ZZ
            ck('range_basis_independence', (MM.inv()*(ZZ.T*G*ZZ)*MM.inv()*(ZZ.T*G.inv()*ZZ)).det()==detdef)
            # Scaling S is irrelevant to Q and the relative determinant defect.
            ck('range_scalar_invariance', (3*S)*Z*(9*A).inv()*Z.T*(3*S)==Q)

# Explicit determinant-one invariant-metric countermodel from M14, and a
# contrasting invariant-range model with arbitrarily bad global conditioning.
S=sp.diag(4,sp.Rational(1,4)); Z=sp.Matrix([1,1]); U=sp.diag(1,-1)
P=Z*(Z.T*Z).inv()*Z.T; Q=S*Z*(Z.T*S*S*Z).inv()*Z.T*S
C0=(P+U*P*U)/2; C1=(Q+U*Q*U)/2
ck('det_one_metric_countermodel', S.det()==1 and C0==sp.eye(2)/2 and C1==sp.diag(sp.Rational(256,257),sp.Rational(1,257)))
for m in (2,10,10**6,10**20):
    S=sp.diag(m,sp.Rational(1,m)); Z=sp.Matrix([1,0]); G=S*S
    A=Z.T*G*Z; C=Z.T*G.inv()*Z
    ck('arbitrary_distortion_invariant_range_zero_cost', (A*C).det()==1 and sp.trace(A*C)==1)

# M17: exact local nonunit hook cancellation, block determinant and empty case.
for h in (1,2,7,12,105):
    for a,b in product(range(-3,4), repeat=2):
        # A=hI, C=I; use rational nontrivial off-diagonal integer pairing.
        A=sp.Matrix([[h,0],[a,1]]); C=sp.Matrix([[1,0],[-a,h]])
        ck('integer_left_inverse', C*A==h*sp.eye(2))
        q=sp.Matrix([a,b]); u=C*q
        ck('hook_paid_not_divided_in_valuation_ring', A*u==h*q and all(v.is_Integer for v in u))
        for k in (0,1,3):
            U=sp.Matrix([[a+5,1],[0,b+5]]); gamma=sp.Rational(h+1,2)
            M=sp.diag(U,*([gamma]*k))
            ck('same_family_block_det', M.det()==U.det()*gamma**k)

print(json.dumps({'classification':'synthetic_exact_rational_controls_not_proof', 'python':sys.version.split()[0], 'sympy':sp.__version__, 'counts':dict(sorted(counts.items())), 'checks':sum(counts.values()), 'status':'PASS'},sort_keys=True,indent=2))

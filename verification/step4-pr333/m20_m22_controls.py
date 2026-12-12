#!/usr/bin/env python3
"""Deterministic exact rational finite models, NOT source/Lean proof."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
import random, json, sys
import sympy as sp
C=Counter()
def ck(name, v):
    if v != True: raise ArithmeticError(f'{name}: {v}')
    C[name]+=1

# Strict tail threshold: all decisions made using rational inequalities.
for b in (1000,1001,1024,4096,10000,10**8,10**30):
    e=F(1,b**4)
    ck('large_rank_radical_margin',F(19,2*b*b)<=F(16,b*b))
    ck('large_rank_total_margin',F(4,b)+F(3,2*b*b)<F(1,100))
    ck('strict_squared_angle_margin',2*F(49,100)**2>F(12,25))
    ck('quadratic_vs_quartic',F(12,25*b*b)>F(49,25*b**4))
    ck('cross_block_sufficient_budget',2*F(6,25*b*b)==F(12,25*b*b))
    for d,cf,tf in product((1,2,17,100,10**8),(F(1,100),F(1,2),F(1),F(2)),(F(1),F(2),F(3),F(20))):
        c=cf*d; t=tf*2*d/b**2; a=c/d; u=a*t
        eta=F(12,25)*c/b**2
        ck('large_subspace_loss_contradiction',eta<F(49,100)**2*u)
        ck('unlifted_trace_bound_margin',19*e*d*t<=(4*t/b)**2 and 3*e*d<=3*t/(2*b*b))

# Exact rational finite projections and finite unitary group twirls.
rng=random.Random(333202612022)
for d in (2,3,4,5):
    I=sp.eye(d)
    group=[sp.diag(*signs) for signs in product((-1,1),repeat=d)]
    for rank in range(1,d+1):
        for trial in range(4):
            def basis(n):
                while True:
                    Z=sp.Matrix(d,n,lambda i,j:rng.randrange(-3,4))
                    if Z.rank()==n:return Z
            Z=basis(rank); S=sp.diag(*[rng.randrange(1,8) for _ in range(d)])
            G=S*S; M=Z.T*Z; A=Z.T*G*Z; B=Z.T*G.inv()*Z
            P=Z*M.inv()*Z.T; Q=S*Z*A.inv()*Z.T*S
            eta=rank-sp.trace(P*Q)
            ck('overlap_loss_nonnegative',0<=eta<=rank)
            ck('square_root_free_trace_bound',eta<=sp.trace(M.inv()*A*M.inv()*B)-rank)
            ck('projection_equal_rank',P*P==P and Q*Q==Q and sp.trace(P)==sp.trace(Q)==rank)
            for k in (1,d):
                R=basis(k); J=R*(R.T*R).inv()*R.T
                x=y=loss=sp.Rational(0)
                for U in group:
                    p=U*P*U; q=U*Q*U
                    X=p*J; Y=p*q*J; E=p*(I-q)*J
                    ck('one_sided_decomposition',X==Y+E)
                    ey=sp.trace(Y.T*Y); eq=sp.trace((q*J).T*(q*J)); ee=sp.trace(E.T*E)
                    ck('projector_contraction',0<=ey<=eq)
                    ck('one_sided_local_loss',0<=ee<=eta)
                    x+=sp.trace(X.T*X); y+=eq; loss+=ee
                x/=len(group);y/=len(group);loss/=len(group)
                ck('averaged_triangle_squared',x-y-loss<=0 or (x-y-loss)**2<=4*y*loss)
                ck('averaged_one_sided_budget',loss<=eta)
                ck('averaged_eta_triangle_squared',x-y-eta<=0 or (x-y-eta)**2<=4*y*eta)

# Verify exact determinant/Schur cost from same columns, including empty prefix/suffix.
for d in (1,2,3,4):
    for n in range(d+1):
        k=d-n
        for trial in range(8):
            Z=sp.Matrix(d,d,lambda i,j:rng.randrange(-3,4)); Fm=Z.T*Z
            A=Fm[:n,:n]; B=Fm[:n,n:]; D=Fm[n:,n:]
            prod=sp.prod(D[i,i] for i in range(k))
            if A.det()==0:
                ck('singular_prefix_full_det_zero',Fm.det()==0)
            else:
                Sch=D-B.T*A.inv()*B
                ck('schur_determinant_identity',Fm.det()==A.det()*Sch.det())
                ck('schur_hadamard_budget',0<=Sch.det()<=prod)
                ck('full_defect_no_inverse_needed',0<=Fm.det()<=A.det()*prod)

print(json.dumps({'classification':'synthetic_exact_rational_controls_not_proof','python':sys.version.split()[0], 'sympy':sp.__version__,'counts':dict(sorted(C.items())),'checks':sum(C.values()),'status':'PASS'},sort_keys=True,indent=2))

"""Small exact checks for Sections 2–4 and the dyadic bound. Standard library only."""
import itertools as it
import json
import random
from fractions import Fraction
from math import comb, prod

rng = random.Random(4803)

def det(A):
    if not A:
        return 1
    return sum((-1)**i * a * det([r[:i] + r[i+1:] for r in A[1:]])
               for i, a in enumerate(A[0]) if a)

def val(a, p):
    if a == 0:
        return float('inf')
    s = 0
    while a % p == 0:
        a //= p
        s += 1
    return s

def minor_orders(A, p):
    m, n = len(A), len(A[0])
    last = 0
    for d in range(1, min(m, n)+1):
        order = min(val(det([[A[i][j] for j in J] for i in I]), p)
                    for I in it.combinations(range(m), d)
                    for J in it.combinations(range(n), d))
        yield order - last if order != float('inf') else order
        last = order

def mul(A, B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def change(n):
    A, B = eye(n), eye(n)
    if n > 1:
        for _ in range(3*n):
            i, j = rng.sample(range(n), 2)
            v = rng.choice([-2,-1,1,2])
            A[i] = [x+v*y for x,y in zip(A[i],A[j])]
            for row in B:
                row[j] -= v*row[i]
    assert mul(A,B) == eye(n)
    return A,B

def small(A,p,e):
    return all(a % (p**(e+1)) == 0 for row in A for a in row)

def new_middle(C, d, p, e):
    # Choose Q, M and beta with exactly d bad coordinates before changes of basis.
    b = C+d+2
    Q = [row[:C] for row in eye(b)]
    M = [[0]*C for _ in range(b)]
    beta = [[0]*b for _ in range(C)]
    for i in range(C):
        if i < d:
            beta[i][i] = rng.randrange(3)*p**(e+1)
            beta[i][C+i] = 1
            M[C+i][i] = p**e
        else:
            u = rng.randrange(e+1)
            beta[i][i] = p**u
            M[i][i] = p**(e-u)
        for j in range(C+d,b):
            beta[i][j] = rng.randrange(5)
    M = [[a+p**(e+1)*rng.randrange(-2,3) for a in row] for row in M]
    T, Ti = change(b)
    U, Ui = change(C)
    Q = mul(T,mul(Q,change(C)[0]))
    beta = mul(U,mul(beta,Ti))
    M = mul(T,mul(M,Ui))
    F = Ti[C+d:]
    assert small(mul(F,Q),p,e) and small(mul(F,M),p,e)
    assert small([[a-(i==j)*p**e for j,a in enumerate(r)]
                   for i,r in enumerate(mul(beta,M))],p,e)
    G = mul(beta,Q)
    assert sum(v > e for v in minor_orders(G,p)) == d
    assert b - sum(v == 0 for v in minor_orders(F,p)) == C+d
    return G

def diag(values):
    return [[v*int(i==j) for j in range(len(values))] for i,v in enumerate(values)]

counts = dict(middle=0, ordered=0, strict=0, dyadic=0)
for C in [1,2,3]:
    for p,e,d in it.product([2,3,5],range(4),range(C+1)):
        G = new_middle(C,d,p,e)
        counts['middle'] += 1
        for j in [0,1,4,8]:
            A, B = [mul(change(C)[0],diag([p**rng.randrange(5) for _ in range(C)]))
                    for _ in range(2)]
            Y = mul(mul(A,G),B)
            V = [val(det(K),p) for K in (A,B)]
            bound = 2*max(V)+e*(C-d)+j*d
            assert sum(min(j,v) for v in minor_orders(Y,p)) <= bound
            counts['ordered'] += 1
# Two actual frames from the symmetric power of a shear and the identity.
# Use w^2=p. Each minor is an integer times w to the sum of its row depths.
# Rank of the reduced shallow coefficients is computed independently.
def rank_mod(L,p):
    A=[list(row) for row in L]
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None:
            continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j],-1,p)
        for k in range(r+1,len(A)):
            c=A[k][j]*inv%p
            A[k]=[(x-c*y)%p for x,y in zip(A[k],A[r])]
        r+=1
    return r
for p, degree, shear in it.product([2,3,5],range(1,5),[1,2,3]):
    n=degree+1
    J=eye(n)+[[comb(j,i)*shear**(j-i) if i<=j else 0 for j in range(n)]
               for i in range(n)]
    depths=[i%n for i in range(2*n)]
    last=0
    pivots=[]
    for d in range(1,n+1):
        m=min(2*val(det([[J[i][j] for j in cols] for i in rows]),p)
                +sum(depths[i] for i in rows)
                for cols in it.combinations(range(n),d)
                for rows in it.combinations(range(2*n),d))
        pivots.append(m-last)
        last=m
    assert max(pivots)<=degree
    budget=0
    for tau in range(degree):
        V=n-rank_mod([row for row,dep in zip(J,depths) if dep<=tau],p)
        assert sum(u>tau for u in pivots)<=V
        budget+=V
        counts["strict"]+=1
    assert sum(pivots)<=budget
# Also allow value group (1/6)Z, hence valuations between multiples of v(w).
counts['fractional']=0
for x in range(1,21):
    for i in range(3*x+1):
        value=Fraction(i,6)
        assert sum(2*value>t for t in range(x))==(i+2)//3<=x
        counts['fractional']+=1
# The precision counterexample in Section 3.
p,e = 3,2
assert not small(mul([[0,1]],[[0],[p**e]]),p,e)
assert list(minor_orders(mul([[0,1]],[[1],[0]]),p)) == [float("inf")]
for n in range(1,301):
    primes = [p for p in range(n+1,2*n+1) if all(p%d for d in range(2,p) if d*d<=p)]
    assert comb(2*n,n) % prod(primes) == 0
    assert comb(2*n,n) <= 4**n
    counts['dyadic'] += 1
print(json.dumps(counts,sort_keys=True))

"""Exact rational regression controls; not a Lean or analytic proof."""
from fractions import Fraction as F
from math import comb, factorial
import json

checks = 0

def require(ok, label):
    global checks
    if not ok:
        raise ValueError(label)
    checks += 1


def trim(p):
    p = tuple(F(x) for x in p)
    while len(p) > 1 and p[-1] == 0:
        p = p[:-1]
    return p or (F(0),)


def add(p, q):
    return trim((p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                for i in range(max(len(p), len(q))))


def scale(p, c):
    return trim(c*x for x in p)


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    r = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for k, b in enumerate(q):
            r[i+k] += a*b
    return trim(r)


def deriv(p):
    return trim(i*p[i] for i in range(1, len(p)))


def primitive(p):
    return trim([F(0)]+[p[i]/(i+1) for i in range(len(p))])


def ev(p, x):
    return sum((c*x**i for i, c in enumerate(p)), F(0))


def shift(p, a):
    return trim(sum((p[k]*comb(k,i)*a**(k-i) for k in range(i,len(p))), F(0))
                for i in range(len(p)))


def mode_d(p, r):
    return add(deriv(p), scale(p,r))


def inverse_exp_deriv(p, c):
    q = [F(0)]*len(p)
    for i in reversed(range(len(p))):
        q[i] = (p[i] - ((i+1)*q[i+1] if i+1 < len(p) else 0))/c
    q = trim(q)
    require(mode_d(q,c)==p, 'exponential antiderivative')
    return q


def successor(a,b):
    ia,ib = primitive(a),primitive(b)
    p,q = inverse_exp_deriv(a, F(1)),inverse_exp_deriv(b,F(-1))
    return sub(sub(sub(ia,(ia[0],)),(q[0],)),p), add(sub(add(q,(p[0],)),ib),(ib[0],))


def green_jet(a,b,n):
    for _ in range(n):
        a,b = mode_d(a,F(1,2)),mode_d(b,F(-1,2))
    return a[0]+b[0]


def sample_pair(p,r,n):
    a,b = p,(F(0),)
    for k in range(n):
        a,b = sub(scale(a,-F(2*k+1,2)),mode_d(a,r)), add(a,sub(scale(b,-F(2*k+1,2)),mode_d(b,r)))
    return a,b


def integ(p,a,b):
    q = primitive(p)
    return ev(q,b)-ev(q,a)


def bernoullis(n):
    b = [F(1)]
    for m in range(1,n+1):
        b.append(-sum((F(comb(m+1,k))*b[k] for k in range(m)),F(0))/F(m+1))
    return b


# j=1 and j=2 separately, then the all-order recurrence on finite test orders.
a,b = (F(1),),(F(-1),)
for j in range(1,17):
    if j == 1:
        require((a,b)==((F(1),),(F(-1),)), 'literal first Green branch')
    if j == 2:
        require((a,b)==((F(-2),F(1)),(F(2),F(1))), 'literal second Green branch')
    require(len(a)<=j and len(b)<=j,'Green degree')
    for n in range(2*j):
        require(green_jet(a,b,n)==int(n==2*j-1),'Green seam jet')
        ap,aq = sample_pair(a,F(1,2),n)
        bp,bq = sample_pair(b,F(-1,2),n)
        require(max(map(len,(ap,aq,bp,bq)))<=j,'sampling derivative degree')
        require(ap[0]+bp[0]==(-1 if n==2*j-1 else 0),'sampling log coefficient at seam')
        require(aq[0]+bq[0]==0,'sampling constant coefficient at seam')
    an,bn = successor(a,b)
    require(sub(mode_d(mode_d(an,F(1,2)),F(1,2)),scale(an,F(1,4)))==a,'Green ODE positive mode')
    require(sub(mode_d(mode_d(bn,F(-1,2)),F(-1,2)),scale(bn,F(1,4)))==b,'Green ODE negative mode')
    a,b = an,bn

# Real-endpoint Euler--Maclaurin, including noninteger last cells and z=1.
bn = bernoullis(10)
polys = [trim([0]*k+[1]) for k in range(11)] + [trim([2,-3,5,-7,11])]
for p in polys:
    for n in range(1,11):
        jets=[p]
        for _ in range(n): jets.append(deriv(jets[-1]))
        betas = [trim(F(comb(k,i))*bn[k-i]/factorial(k) for i in range(k+1)) for k in range(n+1)]
        for numerator in range(4,29):
            z = F(numerator,4)
            N = z.numerator//z.denominator
            lhs = sum((ev(p,F(k)) for k in range(1,N+1)),F(0))
            boundary = sum(((-1)**k*(ev(betas[k],z-N)*ev(jets[k-1],z)-bn[k]/factorial(k)*ev(jets[k-1],F(1))) for k in range(1,n+1)),F(0))
            remainder = sum((integ(mul(shift(betas[n],-F(k)),jets[n]),F(k),min(F(k+1),z)) for k in range(1,N+1)),F(0))
            rhs = integ(p,F(1),z)+ev(p,F(1))+boundary+(-1)**(n+1)*remainder
            require(lhs==rhs,'exact real-endpoint Euler--Maclaurin')

# Exponent algebra, not a cancellation test.
for j in range(1,65):
    alpha = F(1,4*j)
    require(F(1,2)-2*j*alpha==0,'standard cutoff exponent')
    for k in range(1,16):
        a = F(k,16)
        require((1-a)*2*j+F(1,2)-2*j==F(1,2)-2*j*a,'arbitrary cutoff exponent')

print(json.dumps({'status':'EXACT_RATIONAL_CONTROLS_PASS','checks':checks,'proof_authority':False},sort_keys=True))

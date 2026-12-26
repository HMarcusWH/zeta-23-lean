"""Exact arithmetic used by the S5 transfer. Extracted from the finite replays."""
import heapq
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, isqrt, factorial as fac
from functools import lru_cache

def require(v, msg):
    if not v:
        raise ArithmeticError(msg)

def elementary(n):
    mu=[1]*(n+1)
    mu[0]=0
    composite=bytearray(n+1)
    primes=[]
    for p in range(2,n+1):
        if composite[p]:
            continue
        primes.append(p)
        for i in range(p,n+1,p):
            if i>p:
                composite[i]=1
            mu[i]*=-1
        for i in range(p*p,n+1,p*p):
            mu[i]=0
    return mu,primes

def mul(f,g,H):
    c=defaultdict(int)
    a=sorted(g.items())
    for i,x in f.items():
        for j,y in a:
            if i*j>H:break
            c[i*j]+=x*y
    return {i:Q(v) for i,v in c.items() if v}

def add(*terms):
    out=defaultdict(int)
    for t,a in terms:
        for i,v in a.items():out[i]+=t*v
    return {i:Q(x) for i,x in out.items() if x}

def series(f,H,log=False):
    require(f[1]==1,'unit')
    g=add((1,{1:1}),(-1,f))
    u={1:Q(1)}
    out={} if log else u
    k=1
    while u:
        u=mul(u,g,H)
        if u:out=add((1,out),(Q(-1,k) if log else 1,u))
        k+=1
    return out

def rate(f,H):
    """Solve Omega(f) = f * Omega(log_* f) on the generated monoid."""
    require(f[1]==1,'unit')
    def length(n):
        d=k=0
        while n>1:
            if d<2:d=2
            if d*d>n:return k+1
            if n%d==0:n//=d;k+=1
            else:d+=1
        return k
    support=sorted((n,x) for n,x in f.items() if n>1)
    state={n:length(n)*x for n,x in support}
    q=list(state)
    heapq.heapify(q)
    out={}
    while q:
        n=heapq.heappop(q)
        y=state.pop(n)
        if not y:continue
        out[n]=Q(y,length(n))
        for d,x in support:
            if n*d>H:break
            if n*d not in state:
                heapq.heappush(q,n*d)
                state[n*d]=0
            state[n*d]-=x*y
    return out

def cheb(m):
    # T_m(1-2z)
    a,b=[1],[1,-2]
    for j in range(1,m):
        c=[0]*(j+2)
        for i,x in enumerate(b):
            c[i]+=2*x
            c[i+1]-=4*x
        for i,x in enumerate(a):c[i]-=x
        a,b=b,c
    return b

def square(a):
    t=[0]*(2*len(a)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(a):t[i+j]+=x*y
    return t

def verify(m,t):
    # Polynomial identity T_m^2 + z(1-z)(T_m')^2/m^2 = 1 for the shifted T.
    require(len(t)==m+1 and t[0]==1,'degree or endpoint')
    v=[x*m*m for x in square(t)]
    for i,x in enumerate(square([i*t[i] for i in range(1,m+1)])):
        v[i+1]+=x
        v[i+2]-=x
    require(v==[m*m]+[0]*(2*m),'Chebyshev identity')
    b=[(-1)**i*x for i,x in enumerate(t)]
    require(min(b)>0,'signs')
    return sum(b),b

Z=1<<288

def logpart(a,b):
    # 105 odd powers. Each floor has loss < 1 and a/b <= 1/3.
    require(0<=3*a<=b,'range reduction')
    t=a*Z//b
    s=0
    aa,bb=a*a,b*b
    for j in range(1,210,2):
        s+=2*t//j
        t=t*aa//bb
    return s
TWO=logpart(1,3)
@lru_cache(maxsize=16384)
def lograt(a,b):
    # a/b >= 1. Return integer endpoints with denominator Z.
    u=a.bit_length()-b.bit_length()
    if a<(b<<u):u-=1
    require(0<=u<=100,'positive log')
    d=b<<u
    l=u*TWO+logpart(a-d,a+d)
    return l,l+512*(1+u)

def growing(N,j):
    # Bound exp(j/sqrt(N)), all arguments in [0,5].
    require(j*j<=25*N,'exponential range')
    t=isqrt(j*j*Z*Z//N)
    l=r=Z
    for k in range(160,0,-1):
        l=Z+l*t//(k*Z)
        r=Z-(-r*(t+1)//(k*Z))
    require(2*5**161*Z<fac(161),'tail')
    return l,r+1

def product(a,b,c,d):
    v=[a*c,a*d,b*c,b*d]
    return min(v)//Z,-(-max(v)//Z)


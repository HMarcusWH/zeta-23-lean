"""Finite component controls. No automorphic identities or asymptotic statements tested."""
from itertools import product, combinations
from fractions import Fraction as Q
from collections import Counter
import math
import mpmath as mp
import sympy as sp

n=Counter()
def guard(name, ok):
    if not ok:
        raise ArithmeticError(name)
    n[name]+=1

for q in (3,5,7,11,13,17,19):
    for r in (2,3,4):
        if r>=q or q**r > 7000: continue
        x=sp.symbols('x')
        good=Counter()
        for v in product(range(q),repeat=r):
            if not v[0]: continue
            f=sp.Poly.from_list([1]+list(v[::-1]),x,modulus=q)
            if not f.is_sqf: continue
            roots={t for t in range(1,q) if (pow(t,r,q)+sum(c*pow(t,i,q) for i,c in enumerate(v)))%q==0}
            for h in (1,2,3):
                if not any(pow(t,h,q)==1 for t in roots):
                    good[h]+=1
        primitive=int(sp.totient(q**r-1))//r
        for h in (1,2,3):
            lower=(1-Q(r,q))/q**r
            eps=Q(1+h+2*r,q)
            guard('monics',good[h]>=q**r-(1+h+r)*q**(r-1))
            guard('A',1-good[h]*lower<=eps)
            guard('B',1-(good[h]-primitive)*lower<=eps+Q(1,r))
        guard('primitive',primitive>=1 and r*primitive==sp.totient(q**r-1))
        if q>=2*r:
            guard('primitive fraction',primitive*lower>=Q(1,4*r*(1+r*q.bit_length())))
for a in range(2,5001):
    guard('totient',int(sp.totient(a))*(1+len(sp.factorint(a)))>=a)
for size in (2,4,6,8,10):
    data=[v for v in product(range(2),repeat=size) if sum(v)%2==0]
    for k in range(size):
        for S in combinations(range(size),k):
            guard('proper marginals',sum(all(not v[i] for i in S) for v in data)*2**k==len(data))
    guard('joint is different',len(data)*2==2**size)
for p in (3,5,7):
    I=sp.eye(2)
    for v in product(range(3),repeat=4):
        if not any(v):continue
        for depth in (1,2):
            A=I+(p**depth)*sp.Matrix(2,2,v)
            for power in (2,p,p*p):
                B=A**power-I
                a=p**(depth+(power==p)+2*(power==p*p))
                guard('torsion depth',all(int(t)%a==0 for t in B) and any(int(t)%(a*p)!=0 for t in B))
# A compact positive convolution for synthetic signed sites.
mp.mp.dps=70
sites=[(mp.mpf('.901')+mp.mpf(j)/400, mp.sqrt(j+1)*j) for j in range(1,10)]
law=[(0,1)]
for b,g in sites:
    h=mp.pi/g
    u=mp.exp((1-b)*h)
    law=[(t+a,p*c/(1+u)) for t,p in law for a,c in ((0,1),(h,u))]
guard('probability',abs(mp.fsum(p for t,p in law)-1)<1e-60 and min(p for t,p in law)>0)
for b,g in sites:
    for sgn in (1,-1):
        for offset in (0,10,31):
            guard('zero removal',abs(mp.fsum(p*mp.exp((b-1+sgn*mp.j*g)*(t+offset)) for t,p in law))<1e-60)
# Small rational analogues of the grid and the lower boundary cap.
for z in (2,3,5,6,11,16,31):
    for N in (1,9,24):
        b1=N*2**120
        a1=z*b1
        for i in (0,1,7,11,27,42):
            y=z**9*(1+Q(i,z**4))
            b2=N*min(math.ceil(a1/(N*y)),a1//(N*z**9))
            u=Q(a1,b2)
            guard('rounding',u>=z**9 and math.ceil(a1/(u*N))*N==b2 and a1//z==b1)
            guard('perturbation',abs(u/y-1)<=2*N*y/a1)
for k,v in sorted(n.items()):print(k,v)
print('PASS',sum(n.values()),'component controls')
print('The convolution is numerical. The marginal, arithmetic and rounding fixtures are exact.')

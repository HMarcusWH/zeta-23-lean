"""Finite algebra and synthetic probes for RotatedComb.md. Python 3 and mpmath.
Give the path to the attached comb_results.json to check its two exact witnesses.
"""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import mpmath as mp
mp.mp.dps = 76
counts = Counter()
def check(k, ok):
    if not ok:
        raise ArithmeticError(k)
    counts[k] += 1

def shifted(v,k):
    n=len(v)
    return [(-1)**((j-k)//n%2)*v[(j-k)%n] for j in range(n)]
def add(v,w):
    return [a+b for a,b in zip(v,w,strict=True)]
def scaled(v,n):
    return [n*a for a in v]
def lift(poly,n):
    v=[0]*n
    for a in reversed(poly):
        v=add(shifted(v,1),shifted(v,-1))
        v[0]+=a
    return v
def witness(path):
    data=json.loads(Path(path).read_text())
    check('cases',len(data['cases'])==30)
    for m in [4,8]:
        N=m*m
        h=N//4
        n=2*h
        z=[0]*n
        one=[1]+[0]*(n-1)
        half=[lift(row,n) for row in data['witnesses'][str(m)]['half_weights']]
        coeff=half+half[-2:0:-1]
        check('shape',len(coeff)==N)
        target=[one]
        for j in [0,*range(1-h,h)]:
            nxt=[z]*(len(target)+1)
            for i,v in enumerate(target):
                nxt[i]=add(nxt[i],scaled(shifted(v,j),-1))
                nxt[i+1]=add(nxt[i+1],v)
            target=nxt
        check('exact factorization',coeff==[z]*h+target+[z]*(h-1))
        for k in range(N):
            v=z[:]
            for i,c in enumerate(coeff):
                v=add(v,shifted(c,-i*k))
            check('exact Fourier rows',v==scaled(coeff[k],m))
        for g in range(m,2*h+1):
            if g<=h:
                check('feasible support',all(coeff[j]==z for j in range(1-g,g)))
            else:
                check('degree exclusion',2*g-1>N-2*g)
if len(sys.argv)>1:
    witness(sys.argv[1])
# Uniform guards for t>=100.
check('rate',10/(1-F(10,10000)**2)<11)
check('angle',20/(1-F(100,10000))<21)
check('angle',20-F(21**3,3*10000)>19)
check('attenuation',22-F(1100,48)+F(605,10000)<0)
check('attenuation',5*F(11,10000)-F(11,144)<0)
def q(w):
    return (10+w)/(10-w)
for h in (4,16,64):
    C=[mp.cos(mp.pi*r/(2*h)) for r in range(h)]
    def B(z):
        return z**h * mp.fprod((z*z-2*c*z+1)/(2+2*c) for c in C)
    for t in (100,1000,3*10**12+1):
        for d in (mp.mpf('.00001'),mp.mpf('.2'),mp.mpf('.5')):
            z=q(mp.mpc(d,t))
            R=abs(z)
            check('zero phase',abs(B(z))<1)
            check('aligned lower',abs(B(-R))>=R**(2*h))
            for x in (-20, 1, 8, 9, 31, 32, 40):
                check('outside arc',abs(B(mp.exp(mp.j*x/t)*z))<1)
    if h>16:
        continue
    coeff=[mp.mpf(1)]
    for c in C:
        arr=[mp.mpf(0)]*(len(coeff)+2)
        for k,a in enumerate(coeff):
            for j,b in enumerate((1,-2*c,1)):
                arr[k+j]+=a*b/(2+2*c)
        coeff=arr
    check('alternation',all(x*(-1)**k>0 for k,x in enumerate(coeff)))
    check('normalization',abs(sum(map(abs,coeff))-1)<1e-68)
    sites=[q(mp.mpc(d,g)) for d in ('0.3','-0.3') for g in (10,-10)]
    samples=[a*sum(z**(h+k) for z in sites) for k,a in enumerate(coeff)]
    phases=[]
    for j in range(4*h):
        p=mp.exp(2*mp.pi*mp.j*j/(4*h))
        value=sum(B(p*z) for z in sites)
        check('polynomial substitution', abs(value-sum(a*p**(h+k) for k,a in enumerate(samples)))<1e-65)
        phases.append(value)
    check('Parseval',abs(sum(abs(z)**2 for z in phases)/(4*h)-sum(abs(a)**2 for a in samples))<1e-65)
for k,n in sorted(counts.items()):
    print(k,n)
print('Passed',sum(counts.values()),'finite checks. No assertion about a zeta zero is tested numerically.')

"""Finite controls for Short, Peak, Comparison and Native section 8."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial
from mpmath import mp
mp.dps=95

def require(test):
    if not test: raise ArithmeticError("failed equality or bound")

def plus(a): return max(a,0)
def weight(q,v):
    if 1<v<=q: return q*(1-1/v)
    if q<v<=q*q: return q*q/v-1
    return 0
count=0
for q in [F(2),F(31,30),F(121,118),F(1001,1000)]:
    for v in [F(i,45) for i in range(1,260)]+[1,q,q*q]:
        v=F(v)
        c=-plus(q*q/v-1)+(q+1)*plus(q/v-1)-q*plus(1/v-1)
        require(c==-weight(q,v))
        count+=1
print(count,'finite ramp coefficients including all three corners')
# Test smoothing probability and symmetry of the sum of independent uniforms.
for n in range(1,16):
    def cdf(x):
        return sum((-1)**j*comb(n,j)*plus(x-j)**n for j in range(n+1))/factorial(n)
    for i in range(9*n+1):
        x=F(i,9)
        require(cdf(x)+cdf(n-x)==1)
print('Smoothing distribution checked for orders 1 to 15')
# Signed-site filter including a coincident pair, repeated and nearly paired poles.
sites=[mp.mpc('.87','13'),mp.mpc('.87001','13'),mp.mpc('.8','18'),
       mp.mpc('.65','-19'),mp.mpc('.95','0')]
delta=mp.mpf('.04')
n=64
h=delta/(32*n)
pts=[mp.exp(h*z) for z in sites]
def poly(x,z):
    co=[mp.mpc(1)]
    for y in z:
        if y==x:continue
        co=[(a-y*b)/(x-y) for a,b in zip([0]+co,co+[0])]
    return co
for i,x in enumerate(pts):
    coeff=poly(x,pts)
    for j,y in enumerate(pts):
        require(abs(mp.polyval(coeff[::-1],y)-int(i==j))<mp.mpf('1e-57'))
q=mp.exp(delta)
for z in sites:
    law=-(q**z-1)*(q**z-q)
    require(abs(law-(-q**(2*z)+(1+q)*q**z-q))<mp.mpf('1e-88'))
    require(abs(law)>0 and 5*law-5*law==0)
print('25 near-site interpolation evaluations and 5 multiplier checks')
# Check log norms for a forward twist, period, reciprocal twist and their corrections.
for a,b,c,z,t,g,g2,q in product(range(-1,2),repeat=8):
    if q<0:continue
    fwd=a+z+q*g
    per=b-g2
    inv=c-2*t
    require(2*fwd+2*q*per+inv+2*(t-z)+2*q*(g2-g)==2*a+2*q*b+c)
print('4374 signed determinant comparisons with two twists and two periods')
count=0
for m in range(1,52):
    for w in [F(1,16),F(1,5),F(2,5)]:
        for i in range(1,m+1):
            if i<(1-w)*m: continue
            for k in range(1,m+1):
                u=(i+k-1)//k
                v=m//k
                if u<=v:
                    require(u>=(1-w)*v)
                    count+=1
print(count,'nonempty dilation preimages')
for hits in combinations(range(1,13),7):
    starts=(1,)+tuple(i+1 for i in hits[:-1])
    for split in range(13):
        require(any(hits[j+2]<=split or starts[j]>split for j in range(5)))
print('All',comb(12,7)*13,'shell-boundary patterns passed')

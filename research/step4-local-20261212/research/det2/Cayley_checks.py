"""Cayley and gamma tests. Rational guards plus synthetic transform checks, no zeta simulation."""
from fractions import Fraction as R
from collections import Counter
import mpmath as mp
from math import comb, factorial
mp.mp.dps=75
count=Counter()
def guard(k,x):
    if not x: raise ArithmeticError(k)
    count[k]+=1
H=3*10**12
upper=R(272,100)
guard('mass',R(44,100)/4**6 < R(1,1000))
guard('ordinary factor',R(65,64)**2*R(17,10)*(1+R(1,9000))**12<4)
guard('tails',(1+R(20,1)/(10-R(3,2)))<4)
q0=R(10,(H-1)**2)
guard('atanh',q0/(1-q0*q0)<R(112,10**26))
guard('short bound',R(44,100)*upper**112/H**6<R(1,10**20))
pwr=2*sum(k+1 for k in range(1,41))
guard('dyadic power',pwr==1720)
guard('long bound',R(44,100)*2**pwr*upper**1120/H**86<R(1,10**60))
J=H*H*10000//9851
guard('disk number', J==9136128311846513044360978)
guard('near disk',(3000175332800-1)**2>R(9851,10000)*(J+1))
guard('far disk',(11*H//10-1)**2>J+1)
# The quadratic tie test on a synthetic equal-rate pair.
a,b=R(1,10),R(1,5)
g=R(10)
h2=b*(100+a*a+g*g)/a-100-b*b
guard('tied rate',a*(100+b*b+h2)==b*(100+a*a+g*g))
for k in range(1,100):
    t=R(1,k)
    def score(y): return a/(100+a*a+(y-t)**2)
    guard('conjugate separation',score(g)>score(-g))
    guard('polynomial comparison', (score(g)-score(-g))*(100+a*a+(g-t)**2)*(100+a*a+(-g-t)**2)==4*a*g*t)
def q(z):return (10+z)/(10-z)
def kernel(n,z):
    return (-1)**n+sum((-1)**(n-k)*comb(n,k)*20**k*mp.gammainc(k,0,(10-z)*10*n)/((10-z)**k*factorial(k-1)) for k in range(1,n+1))
def direct(n,z):
    f=lambda t: 20*mp.exp((z-10)*t)*sum((-1)**(n-k)*comb(n,k)*(20*t)**(k-1)/factorial(k-1) for k in range(1,n+1))
    return (-1)**n+mp.quad(f,[0,1,3,10*n])
for n in (1,2,3,4,8,12):
    b=mp.power(n,-mp.mpf('.25'))
    for re,im in (('0',6),('.31',7),('-.31',-7),('.5',4)):
        z=mp.mpc(re,im)-mp.j*b
        u,v=kernel(n,z),kernel(n,-z)
        guard('reciprocal identity',abs(q(z)*q(-z)-1)<1e-68)
        guard('power truncation',abs(u-q(z)**n)<(4*mp.exp(-10))**n)
        guard('product truncation',abs(u*v-1)<2*(16*mp.exp(-10))**n)
        if n<4:guard('direct polynomial integral',abs(u-direct(n,z))<1e-60)
        s=10+mp.power(n,-mp.mpf(1)/3)
        w=mp.mpc(re,im)-mp.j*mp.power(n,-mp.mpf(2)/3)
        full=(s/(s-w))**(n+1)
        cut=full*mp.gammainc(n+1,0,(s-w)*2*n/s)/factorial(n)
        guard('gamma truncation',abs(cut-full)<2*mp.exp(-mp.mpf('.2')*n))
# A symmetric synthetic quartet exhibits growth while its diagonal is fixed.
def example(n,displacement):
    sites=[mp.mpc(x*displacement,7*y) for x in (-1,1) for y in (-1,1)]
    b=mp.power(n,-mp.mpf('.25'))
    Z=sum(q(w-mp.j*b)**n for w in sites)/4
    Q=sum((q(w-mp.j*b)*q(-w+mp.j*b))**n for w in sites)/4
    return abs(Z),Q
for n in (10,100,1000,10000):
    z0,Q0=example(n,0)
    z1,Q1=example(n,mp.mpf('.3'))
    guard('diagonal preserved',max(abs(Q0-1),abs(Q1-1))<1e-65)
    guard('line bound',z0<=1)
    if n>=1000:guard('quartet growth',mp.log(z1)>mp.mpf('.03')*n)
for key in sorted(count):print(key,count[key])
print('PASS',sum(count.values()),'rational guards and high precision tests')
print('Synthetic spectra check the identities. Only the analytical proof applies to zeta.')

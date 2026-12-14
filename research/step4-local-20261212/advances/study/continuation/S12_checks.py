"""Finite checks for Join §2 and S12 §§1–5. No claims about zeros at untested heights."""
from fractions import Fraction as F
from math import gcd, factorial, log, exp
from cmath import exp as cexp
import mpmath as mp
from sympy import isprime, primerange, totient

def check(test):
    if not test:
        raise ArithmeticError("check failed")

ell = F(4096)
r = F(203,100)*(480/ell**2+F(278,100)/ell**3)
check(r<F(59,10**6))
check((2+2*r+F(24304,100)/ell**4)/(1-F(1,10**9))<F(200012,100000))
check((3+2*r+F(204,100)/ell**4)/(1-F(1,10**9))<F(300012,100000))
check(F(19002,1000)*100**2<10**6)
M, d = 18480, 9239
check(isprime(d) and gcd(d,M)==1 and totient(M)==3840)
for p in (2,3,5,7,11):
    check(pow(p,(d-1)//2,d)==1)
check(max(exp(7/8)/8,4*exp(-3))<5/8)
check((31/30)*max(exp(.5)/2,2/exp(1))<1)
print("Geometry caps, threshold, progression and tail constants passed")
# Compare Taylor extraction before and after the polynomial division in (5).
mp.mp.dps = 60
A=mp.mpf(1)/3840
C=mp.mpf(11)/7
sites=[(mp.mpc('.75','1.2'),3),(mp.mpc('.75','-1.2'),3),
       (mp.mpc('.51','0'),-2),(mp.mpc('.61','2.3'),-1)]
def H(w):
    return ((C+mp.log(d))/w-A/w**2+
            sum(A*m/(rho*(1-rho)*(w-rho)) for rho,m in sites))
counter=0
for v in [0,-5,mp.mpf('.7'),13]:
    s=mp.mpc(2,v)
    coeff=mp.taylor(lambda z: -(s-z)*(s-z-1)*H(s-z)-A-C*(s-z),0,12)
    for k in range(2,13):
        exact=A*(sum(m/(s-rho)**(k+1) for rho,m in sites)-s**(-k-1))
        check(abs(coeff[k]-exact)<mp.mpf("1e-50"))
        counter+=1
print(counter,"complex Taylor identities passed on synthetic poles")
# Two independent enumerations of the inert prime part on a small annulus.
k=4
lo,hi=exp(k/8),exp(4*k)
prime_set=[p for p in range(1,int(hi)+1,M)
           if p>=lo and isprime(p) and pow(p,(d-1)//2,d)==d-1]
sieve_set=[p for p in primerange(2,int(hi)+1)
           if p>=lo and p%M==1 and pow(p,(d-1)//2,d)==d-1]
check(prime_set and prime_set==sieve_set)
def D(v):
    return 1/(3840*(1+1j*v)**(k+1))-sum(2*log(p)**(k+1)*cexp(-1j*v*log(p))/
                (p*p*factorial(k)) for p in prime_set)
for j in range(k*k+1):
    check(abs(D(j/k)-D(-j/k).conjugate())<1e-18)
B=max(abs(D(j/k))/(1+(j/k)**2) for j in range(-k*k,k*k+1))
print("d=9239 k=4:",len(prime_set),"primes from two enumerations. B_4 =",format(B,'.12g'))

# Test the tent and the three-point probabilities of Grid.md.
def weight(v):
    if 1 <= v <= 2:
        return 2-2/v
    if 2 < v <= 4:
        return 4/v-1
    return F(0)
for num in range(1,501):
    v=F(num,100)
    ramp=lambda k:max(F(0),F(k)/v-1)
    check(-ramp(4)+3*ramp(2)-2*ramp(1)==-weight(v))
for j in range(1,101):
    delta=mp.mpf(j)/103
    gam=mp.mpf(j)/4
    h=mp.mpf(1)/10000
    v=h*mp.ceil((2*mp.pi/3)/(gam*h))
    check(2*mp.pi/3<=v*gam+mp.mpf("1e-56") and v*gam<=5*mp.pi/6)
    points=[(-v,mp.exp(delta*v)),(mp.mpf(0),-2*mp.cos(gam*v)),(v,mp.exp(-delta*v))]
    check(all(a>0 for _,a in points))
    for sign in (-1,1):
        chk=sum(a*mp.exp((delta+1j*sign*gam)*u) for u,a in points)
        check(abs(chk)<mp.mpf("1e-54"))
print("500 tent identities and 100 conjugate-pair probability tests passed")

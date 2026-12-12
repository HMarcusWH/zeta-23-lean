"""Rational guards for the uniform-in-n Gram estimate in Scale.md.
Ordinates themselves are checked by verify_pair.py.
"""
from fractions import Fraction as F
from math import factorial
def need(test):
    if not test:
        raise ArithmeticError("failed rational comparison")
def exp_upper(x):
    terms = [x**j/factorial(j) for j in range(19)]
    return sum(terms)+2*x**19/factorial(19)
def sinh_upper(x):
    return sum(x**j/factorial(j) for j in range(1,18,2))+2*x**19/factorial(19)
H=3*10**12
Q=24*10**11
N=20000
r=F(762,1000)
x=F(12499,10000)
y=F(1,40)
need(F(H-22,Q)>x)
s=sum((-1)**j*x**(2*j)/factorial(2*j+1) for j in range(7))
need(s*s+sinh_upper(y)**2/x**2<r*r)
need(exp_upper(y)/3 < r)
need(exp_upper(y)*F(H,H-22)<F(11,10))
need(exp_upper(2*y)*16*F(11,10)**8*F(11,100)<100)
e=F(1649,1000)
need(exp_upper(F(1,2))<e and e*r*r<1)
need(100*Q**8 * e**N * r**(2*N-8)<F(1,10**270))
print('PASS high-site modulus and decreasing matrix tail < 10^-270')
d=F(8,10**25)
need(F(36,7*Q**2)>d)
need(2*N*d/(1+2*N*d)>F(3,10**20))
need(10**4*F(3,10**20)**2/4-F(1,10**270)>F(1,10**36))
print('PASS uniform lower eigenvalue > 10^-36 for 20 <= q <= 2400000000000, all n >= 20000')
need(exp_upper(y)*F(26,25)/3*exp_upper(F(1,2))<1)
need(exp_upper(y)*F(26,25)/2*exp_upper(F(1,2))<1)
need(exp_upper(y)<F(26,25)+F(1,100))
print('PASS cutoff at 2q + 22 for a nonnegative site score')

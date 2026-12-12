"""Independent central-entry check from the signed ramp, Python standard library."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext, ROUND_HALF_EVEN
from math import comb,isqrt
from pathlib import Path
import json

P=80
S=10**P
L=F(49,4)

def check(x):
    if not x: raise ArithmeticError('certificate failed')

def fixed(d):
    # Correctly rounded to P digits, with 8 more significant digits in context.
    x=F(d)*S
    check(0<=x<10**(P+7))
    return x//1-1, -((-x)//1)+1

def atan(z):
    x=F(1,z)
    a=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(70))
    return a,a+x**141/141

def routine():
    low,high=atan(5)
    u,v=atan(239)
    pi0=16*low-4*v
    pi1=16*high-4*u
    lo=F((8*S*pi0)//1,S)
    hi=F(-((-8*S*pi1)//1),S)
    def logscaled(x):
        return fixed((D(x.numerator)/D(x.denominator)).ln())
    ln0=F(logscaled(lo)[0],S)
    ln1=F(logscaled(hi)[1],S)
    bern=[F(1)]
    for n in range(1,33):
        bern.append(-sum(comb(n+1,k)*bern[k] for k in range(n))/(n+1))
    N=512
    h=sum(F(1,k) for k in range(1,N+1))
    g=h-F(1,2*N)+sum(bern[k]/(k*N**k) for k in range(2,33,2))
    err=abs(bern[32])/(32*N**32)
    a,b=logscaled(F(N))
    gam0=g-F(b,S)-err
    gam1=g-F(a,S)+err
    A=sum(F(4,(4*m+1)**2) for m in range(1,N+1))
    z=F(4*N+5,4)
    A+=(1/z+1/(2*z*z)+sum(bern[k]/z**(k+1) for k in range(2,33,2)))/4
    rem=abs(bern[32])/(4*z**33)
    A0=A-rem
    A1=A+rem
    for m in range(1,11):
        t=F(4*m+1,2)
        a,b=fixed((-D(49*(4*m+1))/8).exp())
        A0-=F(b,S)/t**2
        A1-=F(a,S)/t**2
    # From m=11 on, t L > 250 and successive exponent steps exceed one.
    A0-=F(2,2**250)
    a,b=fixed((D(49)/8).exp())
    B0=4*(F(a,S)-1)-L*((gam1+ln1)/2+pi1/4)+A0
    B1=4*(F(b,S)-1)-L*((gam0+ln0)/2+pi0/4)+A1
    cap=a*a//(S*S)
    check(cap==b*b//(S*S)==208981)
    primes=bytearray([1])*(cap+1)
    cost0=cost1=count=0
    for p in range(2,cap+1):
        if not primes[p]:continue
        for n in range(2*p,cap+1,p):primes[n]=0
        lo,hi=fixed(D(p).ln())
        n=p
        m=1
        while n<=cap:
            t=isqrt(n*S*S)
            u=49*S//4-m*hi
            v=49*S//4-m*lo
            check(0<=u<=v)
            cost0+=lo*u//(t+1)
            cost1+=-((-hi*v)//t)
            n*=p
            m+=1
            count+=1
    check(count==18855)
    H0=2*(B0-F(cost1,S))/L
    H1=2*(B1-F(cost0,S))/L
    box=json.loads(Path(__file__).with_name('box.json').read_bytes())
    outer0,outer1=map(F,box[4][4])
    check(outer0<H0<H1<outer1)
    print('prime powers',count)
    g=10**68
    left=H0*g//1
    right=-((-H1*g)//1)
    check(right==left+1)
    print('H00 strict bounds in units 10^-68',left,right)
    print('PASS independent signed-ramp enclosure strictly inside supplied center interval')

if __name__=='__main__':
    with localcontext() as c:
        c.prec=P+8
        c.rounding=ROUND_HALF_EVEN
        routine()

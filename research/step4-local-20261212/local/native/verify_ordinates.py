"""Line-site verification by Euler--Maclaurin. Requires standard Python 3.11+."""
from decimal import Decimal as D, localcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q
from math import factorial, isqrt, comb
from pathlib import Path

def need(ok):
    if not ok:
        raise ArithmeticError('failed guard')

S=10**24
N=400
J=20
M=10**6
tau=6283185307179586476925287

def at(x):
    y=Q(1,x)
    v=sum((-1)**k*y**(2*k+1)/(2*k+1) for k in range(24))
    return v,v+y**49/49

def preconditions():
    a,b=at(5)
    c,d=at(239)
    need(tau-1 < S*(32*a-8*d)<S*(32*b-8*c)<tau+1)
    need(Q(4**46,factorial(46))<Q(1,10**29))
    need(abs(bern[40])*700**40*20/(factorial(40)*400**40*Q(79,2))<Q(1,10**18))
    need(42+sum(abs(bern[2*j])*Q(2**(2*j-1),factorial(2*j)) for j in range(1,J+1))<44)

def trig(x):
    x=(x+tau//2)%tau-tau//2
    z=S
    a=S
    b=0
    for k in range(1,46):
        z=z*x//(S*k)
        if k%4==0:a+=z
        elif k%4==1:b+=z
        elif k%4==2:a-=z
        else:b-=z
    return a,b

def correction(t):
    # Gaussian rational correction multiplier at N, scaled at the end.
    q=Q(2*t,M)
    a=Q(1,2)-2*N/(1+q*q)
    b=-2*N*q/(1+q*q)
    u=Q(1)
    v=Q(0)
    for k in range(1,2*J):
        u,v=((2*k-1)*u-q*v)/(2*N),((2*k-1)*v+q*u)/(2*N)
        if k%2:
            f=bern[k+1]/factorial(k+1)
            a+=u*f
            b+=v*f
    return int(a*S),int(b*S)

def evaluate(t):
    a=b=0
    for n in range(1,N+1):
        x,y=trig(-t*logs[n]//M)
        x=x*invs[n]//S
        y=y*invs[n]//S
        if n!=N:
            a+=x
            b+=y
        else:
            c,d=correction(t)
            a+=(x*c-y*d)//S
            b+=(y*c+x*d)//S
    return a,b

def verify(data):
    count=0
    last=0
    err=10**10
    for t in data:
        lo=t-10
        hi=t+10
        need(10*M<lo<hi<680*M and lo>last)
        last=hi
        a,b=evaluate(lo)
        c,d=evaluate(hi)
        need(a*c+b*d+err*(abs(a)+abs(b)+abs(c)+abs(d))+2*err**2<0)
        count+=1
    print('Distinct line zeros bracketed',count,'radius 0.000010')
    print('PASS Euler-Maclaurin endpoint phase checks')

bern=[Q(1)]
for n in range(1,41):
    bern.append(-sum(comb(n+1,k)*bern[k] for k in range(n))/(n+1))
with localcontext() as ctx:
    ctx.prec=42
    ctx.rounding=ROUND_HALF_EVEN
    logs=[0]+[int((D(n).ln()*S).to_integral_value()) for n in range(1,N+1)]
invs=[0]+[isqrt((S*S)//n) for n in range(1,N+1)]

if __name__=='__main__':
    preconditions()
    verify(list(map(int,Path(__file__).with_name('guesses.txt').read_text().split())))

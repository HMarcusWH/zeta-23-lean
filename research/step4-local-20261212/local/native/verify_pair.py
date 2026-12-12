"""Line-site verification by Euler--Maclaurin. Requires standard Python 3.11+."""
from decimal import Decimal as D, localcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q
from math import factorial, isqrt, comb
from pathlib import Path

def need(ok):
    if not ok:
        raise ArithmeticError('failed guard')

S=10**68
N=400
J=20
M=10**31
tau=628318530717958647692528676655900576839433879875021164194988918461563

def at(x):
    y=Q(1,x)
    v=sum((-1)**k*y**(2*k+1)/(2*k+1) for k in range(58))
    return v,v+y**117/117

def preconditions():
    a,b=at(5)
    c,d=at(239)
    need(tau-1 < S*(32*a-8*d)<S*(32*b-8*c)<tau+1)
    need(Q(4**96,factorial(96))<Q(1,10**85))
    need(abs(bern[40])*48**40*20/(factorial(40)*400**40*Q(79,2))<Q(1,10**64))
    need(42+sum(abs(bern[2*j])*Q(2**(2*j-1),factorial(2*j)) for j in range(1,J+1))<44)

def trig(x):
    x=(x+tau//2)%tau-tau//2
    z=S
    a=S
    b=0
    for k in range(1,96):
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
    err=10**15
    for t in data:
        lo=t-10
        hi=t+10
        need(10*M<lo<hi<22*M and lo>last)
        last=hi
        a,b=evaluate(lo)
        c,d=evaluate(hi)
        need(a*c+b*d+err*(abs(a)+abs(b)+abs(c)+abs(d))+2*err**2<0)
        count+=1
    print('Distinct line zeros bracketed',count,'radius 1e-30')
    print('PASS Euler-Maclaurin endpoint phase checks')

bern=[Q(1)]
for n in range(1,41):
    bern.append(-sum(comb(n+1,k)*bern[k] for k in range(n))/(n+1))
with localcontext() as ctx:
    ctx.prec=95
    ctx.rounding=ROUND_HALF_EVEN
    logs=[0]+[int((D(n).ln()*S).to_integral_value()) for n in range(1,N+1)]
invs=[0]+[isqrt((S*S)//n) for n in range(1,N+1)]

if __name__=='__main__':
    preconditions()
    a=141347251417346937904572519835625
    b=210220396387715549926284795938969
    verify([a,b])
    p,q=1353620979365,910142917537
    from math import gcd
    need(gcd(p,q)==1)
    need(Q(p,q)-Q(1,q*q)<Q(b-10,a+10)<Q(b+10,a-10)<Q(p,q)+Q(1,q*q))
    need(15*(17*10**9+1)//3+2 < q//10)
    need(Q(3,10**13)<Q(9,10*q))
    # Rational exponential comparisons. Bound remainder by a geometric series.
    def lower(x):
        return sum(x**j/factorial(j) for j in range(80))
    def upper(x):
        return lower(x)+2*x**80/factorial(80)
    for n,z in [(10000,Q(304,100)), (17*10**9,Q(486,100))]:
        need(lower(z*z)>n)
        v=Q(n,3*10**12)*upper(z)
        need(v<(Q(1,10**7) if n==10000 else Q(3,4)))
    need(lower(Q(151,100))>Q(1, Q(225,1000)))
    need(upper(Q(151,100)**2)<10)
    need(1-Q(22**2,6*10)*Q(225,1000)**2*(1+Q(1,30))>Q(1,2))
    need(Q(3,4)**2*upper(Q(57,100))<1)
    need(4*(3*10**12)**6*upper(Q(5))*Q(1,10**140)<Q(1,10**59))
    need(4*(3*10**12)**6*Q(1,lower(Q(7)))**100<Q(1,10**59))
    print("PASS rational ratio bounds, constants and both high-frequency estimates")

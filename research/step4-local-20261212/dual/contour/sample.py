"""Enclose the signed causal pairing by a sampled vertical integral.

Python 3.11+ standard library. See Contour.md for the bounds.
Usage: python3 -IB sample.py [small|all|one of the lengths in RUNS]
"""
import json
from fractions import Fraction as Q
from math import isqrt, comb, factorial
import sys


def require(cond):
    if not cond:
        raise ArithmeticError("unverified contour bound")


def up(n, d):
    require(d > 0)
    return -((-n)//d)


def norm(x,y):
    return isqrt(x*x+y*y)+1


class Ball:
    """Closed complex disk. Components and absolute radius are integers / S."""
    __slots__ = ("x","y","r")

    def __init__(self,x=0,y=0,r=0):
        self.x, self.y, self.r = x,y,r

    def __add__(a,b):
        if type(b) is int:
            return Ball(a.x+b*S,a.y,a.r)
        return Ball(a.x+b.x,a.y+b.y,a.r+b.r)
    __radd__=__add__

    def __neg__(a):
        return Ball(-a.x,-a.y,a.r)

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return -a+b

    def __mul__(a,b):
        if type(b) is int:
            return Ball(a.x*b,a.y*b,a.r*abs(b))
        e = up((norm(a.x,a.y)+a.r)*b.r+norm(b.x,b.y)*a.r,S)+2
        return Ball((a.x*b.x-a.y*b.y)//S,(a.x*b.y+a.y*b.x)//S,e)
    __rmul__=__mul__

    def div(a,n):
        return Ball(a.x//n,a.y//n,up(a.r,n)+2)

    def inv(a):
        s=a.x*a.x+a.y*a.y
        v=isqrt(s)
        require(v>a.r)
        e = up(S*S*a.r,v*(v-a.r))+2
        return Ball(a.x*S*S//s,-a.y*S*S//s,e)

    def __pow__(a,n):
        require(n>=0)
        t=Ball(S)
        while n:
            if n%2:
                t=t*a
            n//=2
            if n:
                a=a*a
        return t

    def conj(a):
        return Ball(a.x,-a.y,a.r)

    def real(a):
        return Ball(a.x,0,a.r)

    def upper(a):
        return Q(a.x+a.r,S)

    def exp(a):
        k=0
        while norm(a.x,a.y)+a.r>S:
            a=a.div(2)
            k+=1
        t=z=Ball(S)
        n=d=1
        while d<4*S:
            z=z*a
            t=t+z.div(d)
            n+=1
            d*=n
        t.r+=1
        for _ in range(k):
            t=t*t
        return t


def exact(v):
    v=Q(v)
    x,r=divmod(v.numerator*S,v.denominator)
    return Ball(x,0,int(r!=0))


def arctan(q):
    p=q
    t=e=k=0
    while p<S:
        t+=((-1)**k)*(S//((2*k+1)*p))
        p*=q*q
        k+=1
    return Ball(t,0,k+1)


def logratio(a,b):
    # 2 atanh(a/b), 0<=a/b<=1/3, using powers with fixed-point floors.
    require(0<=3*a<=b and b>0)
    v=a*S//b
    t=k=0
    while v:
        t+=v//(2*k+1)
        v=v*a*a//(b*b)
        k+=1
    return Ball(2*t,0,6*k+6)


def logn(n):
    k=n.bit_length()-1
    return k*LN2+logratio(n-2**k,n+2**k)


def symbol_grid(b,step,count,Y,digits):
    # Evaluate eta and eta' by Euler acceleration on 1+1/b+i*t.
    N=4*digits+3*Y+10
    require(Y<=1000 and 2**(N-3*Y)>(20+2*Y)*S)
    total=2**N
    tails=total
    rot=[]
    logs=[]
    start=[]
    err=derr=0
    for n in range(1,N+1):
        tails-=comb(N,n-1)
        u=logn(n)
        phase=(-I*step*u).exp()
        base=(-u.div(b)).exp()*exact(Q((-1)**(n-1)*tails,n*total))
        require(2*count*phase.r<=S)
        bound=2*(base.r+count*(phase.r+2))
        err+=bound
        derr+=up(bound*(u.x+u.r),S)+u.r+2
        rot.append((phase.x,phase.y))
        logs.append(u.x)
        start.append((base.x,0))
    two=(-LN2.div(b)).exp()
    twostep=(-I*step*LN2).exp()
    W=exact(Q(1,2)+Q(1,b))
    half=exact(Q(1,4))
    for k in range(count+1):
        ax=ay=dx=dy=0
        for n,((x,y),(r,i),v) in enumerate(zip(start,rot,logs)):
            ax+=x
            ay+=y
            dx-=(x*v)//S
            dy-=(y*v)//S
            start[n]=((x*r-y*i)//S,(x*i+y*r)//S)
        eta=Ball(ax,ay,err+1)
        det=Ball(dx,dy,derr+1)
        w=W+I*step*k
        C=-(det*eta.inv())+LN2*two*(1-two).inv()-(w*w-half).inv()
        yield w,C
        two=two*twostep


def certify(L, K, J, b, mode):
    global S,PI,LN2,I
    L=Q(L)
    require(K>=4 and J<=K and b>=2 and L>=4)
    require(4*b*L == int(4*b*L))
    T=int(4*b*L)
    sigma=Q(1,2)+Q(1,b)
    sig0=Q(1,2)+Q(1,2*b)
    digits=66+int(L*sigma/2)+6*J
    S=10**digits
    I=Ball(0,S)
    LN2=logratio(1,3)
    PI=16*arctan(5)-4*arctan(239)
    require((logn(int(L)) if L.denominator==1 else logn(L.numerator)-logn(L.denominator)).upper()<b)
    lg=logn(L.numerator)-logn(L.denominator)
    require(lg.x-lg.r>(b-1)*S and (lg*K).upper()<=L and (K+1)*(lg.x-lg.r)*L.denominator>L.numerator*S)
    Lb=exact(L)
    omega=PI*Lb.inv()
    M=Q(factorial(2*K))*(omega.upper()**(2*K))
    Om2=(2*K*omega.upper())**2
    mu=4*K-2*J-2
    require(mu>=3)
    def loss(R):
        # Bound both tails together after the 1/T normalization.
        return (Q(64*b*b,mu-1)*ex* M*M * Q(1,R**(mu-1))
                * (1-Om2/(R*R))**(-2*K))
    ex=exact(sigma*L).exp().upper()
    R=3
    tol=Q(1,10**mode)
    while R*R<2*Om2 or loss(R)>tol:
        R+=1
        require(R<=1024)
    step=2*PI.div(T)
    count=up(R*S,step.x-step.r)
    Y=R+1
    require(step.upper()*count<=Y)
    vals=[Ball() for j in range(J+1)]
    e=exact(sigma*L).exp()
    em=exact(-sigma*L).exp()
    phases=[(I*PI*r).div(2*b).exp() for r in range(4*b)]
    qtr=exact(Q(1,4))
    om=[(2*l*omega)**2 for l in range(1,K+1)]
    mult=[omega*omega*(2*l*(2*l-1)) for l in range(1,K+1)]
    for k,(w,C) in enumerate(symbol_grid(b,step,count,Y,digits)):
        w2=w*w
        A=(w2-qtr)*w.inv()
        for d,h in zip(om,mult):
            A=A*(h*(w2+d).inv())
        ph=phases[k%(4*b)]
        v=C*(e*ph+em*ph.conj()-2)*(A*A)
        v=v*(1 if k==0 else 2)
        for j in range(J+1):
            vals[j]=vals[j]+v.real()
            v=v*(-w2)
    # Exact norms from Parseval, with an outward rational upper.
    floor=Q(1,4)
    weights=[Q(comb(2*K,K+l)**2,2**(4*K))*(floor+(2*l*omega.upper())**2)**2
             *(1 if l==0 else 2) for l in range(K+1)]
    p=exact(-L*(2-sig0)).exp().upper()
    den=1-exact(-2*L).exp().upper()
    require(den>0)
    # E aliases are controlled on Re w=sig0.
    aliases=[16*b*b*p*L*sum(v*((2*l*omega.upper())**(2*j))
               for l,v in enumerate(weights))/den for j in range(J+1)]
    tail=loss(R)
    sample=[]
    for j,f in enumerate(vals):
        v=f.div(T)
        err=tail+aliases[j]+Q(v.r,S)
        scale=10**25
        lo=(Q(v.x,S)-err)*scale
        hi=(Q(v.x,S)+err)*scale
        require(Q(v.r,S)<Q(1,10**26))
        sample.append([lo.numerator//lo.denominator,up(hi.numerator,hi.denominator)])
    return dict(L=str(L),K=K,J=J,b=b,R=R,period=T,nodes=count+1,unit="1e-25",
                digits=digits,sample=sample,tail_upper_e25=up(tail.numerator*10**25,tail.denominator),
                alias_upper_e25=max(up(x.numerator*10**25,x.denominator) for x in aliases))


RUNS={"49/4":(4,4,3,4),"16":(5,3,3,11),"25":(7,4,4,13),
      "36":(10,5,4,16),"49":(12,6,4,18),"64":(15,7,5,19),
      "100":(21,9,5,21),"144":(28,11,5,22),"256":(46,15,6,22),"400":(66,19,6,22)}

if __name__=="__main__":
    key=sys.argv[1]
    cases=RUNS if key=="all" else (list(RUNS)[:4] if key=="small" else [key])
    for name in cases:
        row=certify(name,*RUNS[name])
        print(json.dumps(row,separators=(',',':'),sort_keys=True),flush=True)

"""Nine-mode stencil. Use Python 3.11+.

By default, replay the finite analytic constants. Optionally add
--repo PATH with PATH pointing to the Encabulator 2 checkout.
The line-site arithmetic adapts the Zeta-23 verify_pair.py.
"""
from decimal import Decimal as D, localcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q
from math import factorial, isqrt, comb
from pathlib import Path
import sys
import argparse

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
    need(abs(bern[40])*49**40*20/(factorial(40)*400**40*Q(79,2))<Q(1,10**61))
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
        lo=t
        hi=t+10**23
        need(10*M<lo<hi<26*M and lo>last)
        last=hi
        a,b=evaluate(lo)
        c,d=evaluate(hi)
        need(a*c+b*d+err*(abs(a)+abs(b)+abs(c)+abs(d))+2*err**2<0)
        count+=1
    print('Distinct line zeros bracketed',count,'width 1e-8')
    print('PASS Euler-Maclaurin endpoint phase checks')

bern=[Q(1)]
for n in range(1,41):
    bern.append(-sum(comb(n+1,k)*bern[k] for k in range(n))/(n+1))
with localcontext() as ctx:
    ctx.prec=95
    ctx.rounding=ROUND_HALF_EVEN
    logs=[0]+[int((D(n).ln()*S).to_integral_value()) for n in range(1,N+1)]
invs=[0]+[isqrt((S*S)//n) for n in range(1,N+1)]

def finite():
    preconditions()
    a, b, c = 1413472514, 2102203963, 2501085758
    verify([x*10**23 for x in (a,b,c)])
    seen = []
    for k in range(1,1651):
        bounds = []
        for x in (b,c):
            nearest = (2*x*k+a)//(2*a)
            bounds.append(abs(k*x-nearest*a)-k-nearest)
        seen.append((max(bounds),k))
    need(min(seen) == (12740988,39))
    need(400*12740988 > a+c+2)
    need(Q(15*620,6)+1 < 1650)
    need(sum(Q(1,factorial(j)) for j in range(10))+Q(2,factorial(10)) < Q(2719,1000))
    need(sum(Q(29**j,factorial(j)) for j in range(60)) > 3*10**12+1)
    lower = Q(16, 400**2 * 26**14)
    tail = Q(16*51, (3*10**12)**13)*Q(2719,1000)**310
    need(lower-tail > Q(1,10**24))
    print("PASS phase separation, minimum 12740988 at k=39")
    print("PASS normalized gap exceeds 10^-24 up to L=620")
    print("Assumes Platt-Trudgian to 3e12 and analytic arguments in Stencil.md")


def reduce_box(lo,hi):
    """Outward continued-fraction endpoints, with exact containment guards."""
    if hi<0:
        x,y = reduce_box(-hi,-lo)
        return -y,-x
    need(0 < lo <= hi)
    cap = ((1<<48)-1)//max(1,-(-hi//1))
    def sides(z):
        p0,q0,p1,q1 = 0,1,1,0
        n,d = z.numerator,z.denominator
        while True:
            a = n//d
            if q0+a*q1>cap:
                break
            p0,q0,p1,q1 = p1,q1,p0+a*p1,q0+a*q1
            n,d = d,n-a*d
            if d==0:
                return z,z
        k = (cap-q0)//q1
        return sorted((Q(p0+k*p1,q0+k*q1),Q(p1,q1)))
    x,y = sides(lo)[0],sides(hi)[1]
    need(x<=lo<=hi<=y)
    return x,y


def bridge(repo):
    analysis = repo.resolve()/'companions/discovery/analysis'
    need((analysis/'weil.py').is_file() and (analysis/'weil_source.py').is_file())
    sys.path.insert(0,str(analysis))
    import weil
    import weil_source as ws
    goal, = ws.samples()
    need(goal == {"kind": "canonical-weil-source","aperture":"49/4"})
    result = ws.verify(goal,ws.propose(goal))
    g = weil.samples()[3]
    need(g["seed"]==["70","-56","28","-8","1"] and g["parity"]=="even")
    g["aperture"] = "49/4"
    g["shift"] = "0"
    count = 0
    for field,values in result["channels"].items():
        intervals = []
        for pair in values:
            lo,hi = map(Q,pair)
            x,y = reduce_box(lo,hi)
            need(x<=lo<=hi<=y)
            for z in (x,y):
                need(len(str(z))<=32 and abs(z.numerator)<2**48 and z.denominator<2**48)
            intervals.append([str(x),str(y)])
            count += 1
        g[field] = intervals[0] if field=="archScalar" else intervals
    need(count==19)
    out = weil.verify(g,weil.propose(g))
    need(out["status"]=="conditional" and out["sign"]=="positive")
    lower,upper = map(Q,out["interval"])
    nlo,nhi = map(Q,out["physicalNormSquared"])
    need(0<nlo<=nhi and 0<lower<=upper)
    need(Q("3.6394811353e-16") < lower/nhi <= upper/nlo < Q("3.6394811418e-16"))
    print("PASS source to unmodified direction verifier, 19 outward boxes")
    print("PASS 3.6394811353e-16 < Rayleigh < 3.6394811418e-16")
    print("Directional result remains conditional on the source derivation")

    for step in (1,2,3,7,23,37,100):
        y = {i: Q(g["seed"][abs(i)//step]) if i%step==0 else Q(0)
             for i in range(-4*step,4*step+1)}
        diag,mode = weil._pair_weights(y)
        if step==1:
            diag0,mode0 = diag,mode
        for row,orig,off,power in [(diag,diag0,0,4),(mode,mode0,1,3)]:
            for i,val in enumerate(row):
                if (i+off)%step:
                    need(val == (0,0,0))
                else:
                    ref = orig[(i+off)//step-off]
                    need(val == tuple(a*Q(step)**(power-2*k) for k,a in enumerate(ref)))
        if step<=7:
            need((diag,mode)==weil._toeplitz_weights(y))
    print("PASS algebraic folding at steps 1,2,3,7,23,37,100")
    print("Only aperture 49/4 received a source replay")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,help='Riemann-Encabulator-2 checkout')
    args = parser.parse_args()
    finite()
    if args.repo is not None:
        bridge(args.repo)

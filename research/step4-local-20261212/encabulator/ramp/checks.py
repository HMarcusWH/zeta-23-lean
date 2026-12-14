"""Finite exact checks for the signed ramp, its first crossing and the 16-box margins.

Run python -B checks.py [--analysis path/to/companions/discovery/analysis].
The optional path cross-checks the upstream finite profiles and exact primitives.
Uses the Python standard library. No file writes.
"""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import importlib.util
import json
from math import ceil, factorial, isqrt
from pathlib import Path
import sys

UPSTREAM = "56a3a365990f26c685ac29d785cf4a8d4f3ef16a91dde770ae9a7f5330c5f33e"
GRID = 2 ** 136
LIMIT = 2 ** 15
ZERO = (Q(0), Q(0))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def point(x):
    return Q(x), Q(x)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def scale(a, k):
    check(k >= 0, "negative scale")
    return a[0] * k, a[1] * k


def mul(a, b):
    v = [x * y for x in a for y in b]
    return min(v), max(v)


def outward(a):
    return Q((a[0]*GRID)//1, GRID), Q(ceil(a[1]*GRID), GRID)


def decimal(a, digits=16):
    def render(k):
        x = str(abs(k)).rjust(digits+1, "0")
        return ("-" if k < 0 else "") + x[:-digits] + "." + x[-digits:]
    return [render((a[0]*10**digits)//1), render(ceil(a[1]*10**digits))]


def log_unit(x):
    check(1 <= x <= 2, "unit logarithm")
    t = (x - 1) / (x + 1)
    power = t
    value = Q(0)
    for k in range(40):
        value += 2 * power / (2*k + 1)
        power *= t*t
    return value, value + 2 * power / (81 * (1 - t*t))


LOG2 = log_unit(Q(2))


@lru_cache(maxsize=16384)
def logarithm(x):
    x = Q(x)
    check(x >= 1, "log domain")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << e):
        e -= 1
    return outward(add(scale(LOG2, e), log_unit(x / (1 << e))))


def gamma():
    n = 64
    bernoulli = (Q(1,6), Q(-1,30), Q(1,42), Q(-1,30), Q(5,66),
                 Q(-691,2730), Q(7,6), Q(-3617,510))
    a = sum(Q(1,j) for j in range(1,n+1)) - Q(1,2*n)
    a += sum(b / (2*j*n**(2*j)) for j,b in enumerate(bernoulli,1))
    return outward(sub((a,a+Q(43867,798*18*n**18)), logarithm(n)))


EULER = gamma()


def atan_inv(n):
    s = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(16))
    return s, s+Q(1,33*n**33)


def constants():
    n = 128
    # The first Stieltjes constant via Euler-Maclaurin through order four.
    total = ZERO
    for j in range(1,n+1):
        total = add(total,scale(logarithm(j),Q(1,j)))
    l = logarithm(n)
    v = sub(total,scale(mul(l,l),Q(1,2)))
    v = sub(v,scale(l,Q(1,2*n)))
    v = sub(v,scale(sub(point(1),l),Q(1,12*n*n)))
    err = 2*(6*l[1]-11)/(720*n**4)
    st = add(v,(-err,err))
    check(Q("-.07281585") < st[0] <= st[1] < Q("-.07281584"), "Stieltjes")
    check(Q(".57721566") < EULER[0] <= EULER[1] < Q(".57721567"), "Euler")
    pi = outward(sub(scale(atan_inv(5),16),scale(atan_inv(239),4)))
    check(Q("3.1415926535") < pi[0] <= pi[1] < Q("3.1415926536"), "Machin")
    log4pi = logarithm(4*pi[0])[0], logarithm(4*pi[1])[1]
    first = sub(add(point(2),EULER),log4pi)
    second = add(sub(add(point(1),first),scale(mul(pi,pi),Q(1,8))),
                 add(scale(st,2),mul(EULER,EULER)))
    check(first[1] < Q(".047"), "first moment")
    check(second[1] < Q(".000038") < Q(1)/(Q(".25")+Q("14.2")**2)**2
          + Q(1)/(Q(".25")+16**2)**2, "isolation")
    def sinc(x,nterms):
        return sum((-1)**j*x**(2*j)/factorial(2*j+1) for j in range(nterms))
    check(sinc(Q("2.13"),8) > Q(".39") and sinc(Q("2.4"),9) < Q(".29"), "sinc")
    val = Q(".047")*(Q(".25")+Q("14.2")**2)/2*Q(29,39)**16
    der = val/(14*Q(".15")*Q(".29"))
    check(val < Q(".05") and der < Q(".08"), "oscillation errors")
    return {"firstStieltjes":decimal(st,10),"sum_b_sq":decimal(second,10),
            "valueRatioUpper":decimal(point(val),8)[1],"derivativeRatioUpper":decimal(point(der),8)[1]}


def events():
    sieve = bytearray([1])*(LIMIT+1)
    for p in range(2,isqrt(LIMIT)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((LIMIT-p*p)//p+1)
    items = {}
    for p in range(2,LIMIT+1):
        if sieve[p]:
            n = p
            while n <= LIMIT:
                items[n] = p
                n *= p
    return sorted(items.items())


def source(path):
    if not path:
        return None
    raw = (path/"ramp.py").read_bytes()
    check(sha256(raw).hexdigest()==UPSTREAM,"upstream ramp.py differs")
    spec = importlib.util.spec_from_file_location("ramp",path/"ramp.py")
    r = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(r)
    check(r._gamma()==EULER and r.LIMIT==125, "upstream constants")
    check([tuple(z) for z in r._enumerate(LIMIT)]==events(),"upstream event list")
    return r


def endpoint(x,a,b):
    d = sub(a,logarithm(x))
    return sub(scale(d,x),b), sub(d,point(1)), d


def primitives(x,d,b):
    sq = mul(d,d)
    f = sub(scale(b,Q(1,x)),scale(sq,Q(1,2)))
    g = add(scale(add(add(sq,scale(d,2)),point(2)),x),mul(b,sq))
    return f,sub(g,scale(mul(b,b),Q(1,x)))


def positive_difference(f,g):
    v = sub(f,g)
    check(v[1]>=0, "primitive orientation")
    return outward((max(0,v[0]),v[1]))


def cell(l,r,a,b,stats,depth=0):
    el,dl,d1 = endpoint(l,a,b)
    er,dr,d2 = endpoint(r,a,b)
    if min(el[0],er[0])>=0:
        stats["positive"]+=1
        fl,gl = primitives(l,d1,b)
        fr,gr = primitives(r,d2,b)
        return positive_difference(fr,fl),positive_difference(gr,gl)
    # Both tangents majorize the whole concave cell.
    u = min(el[1]+(r-l)*max(0,dl[1]),er[1]+(r-l)*max(0,-dr[0]))
    if u<=0:
        stats["negative"]+=1
        return ZERO,ZERO
    mass = Q(1,l)-Q(1,r)
    if depth>=60 or max(u,u*u)*mass <= Q(1,2**90):
        stats["bracketed"]+=1
        return outward((0,u*mass)),outward((0,u*u*mass))
    mid = Q(l+r,2)
    f1,g1 = cell(l,mid,a,b,stats,depth+1)
    f2,g2 = cell(mid,r,a,b,stats,depth+1)
    return add(f1,f2),add(g1,g2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--analysis",type=Path)
    r = source(parser.parse_args().analysis)
    result = {"constants":constants(),"upstreamCompared":bool(r)}
    powers = events()
    windows = {j:(2**(2*j),2**(3*j)) for j in range(1,6)}
    intervals = {j:(ZERO,ZERO) for j in windows}
    primes = dict(powers)
    points = sorted({1,21318,*primes,*(v for win in windows.values() for v in win)})
    a,b = add(point(1),EULER),ZERO
    stats = {"positive":0,"negative":0,"bracketed":0}
    samples = {}
    count = 0
    for x,y in zip(points,points[1:]):
        if x in primes:
            p = primes[x]
            logp = logarithm(p)
            if r:
                check(r._log(p)==logp,"upstream logarithm differs")
            a,b = outward(add(a,scale(logp,Q(1,x)))), add(b,logp)
        gx = endpoint(x,a,b)[0]
        if x<21319:
            check(gx[0]>0,"earlier sign failure")
            count+=int(x in primes)
        if x in (21317,21318,21319):
            samples[str(x)]=decimal(gx,20)
        if x==21318:
            check(endpoint(y,a,b)[0][1]<0 and y==21319,"first negative event")
            if r:
                try:
                    r._cell(21317,21319,a,b,r._primitive)
                except ValueError as ex:
                    check(str(ex)=="unresolved positive-part cell","unexpected checker outcome")
                else:
                    raise ValueError("the unsigned checker accepted a mixed cell")
        if not any(l<=x<y<=u for l,u in windows.values()):
            continue
        f,g = cell(x,y,a,b,stats)
        for j,(l,u) in windows.items():
            if l<=x<y<=u:
                i,k = intervals[j]
                intervals[j] = add(i,f),add(k,g)
    check(count==2459,"event count")
    result.update(eventSamples=samples,earlierPositiveEvents=count,leafCounts=stats)
    result["windows"]={}
    for j,(f,g) in intervals.items():
        check(max(f[1]-f[0],g[1]-g[0])<Q(1,10**18),"enclosures too wide")
        if r and j<=2:
            for kind,ours in (("literal-ramp-moment",f),("literal-ramp-energy",g)):
                l,u = windows[j]
                goal={"kind":kind,"lower":l,"upper":u}
                theirs = tuple(map(Q,r.verify(goal,r.propose(goal))["interval"]))
                check(max(ours[0],theirs[0])<=min(ours[1],theirs[1]),"upstream mismatch")
        result["windows"][j]={"scaledMoment":decimal(scale(f,2**j)),
                              "scaledEnergy":decimal(scale(g,Q(1,j)))}
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()

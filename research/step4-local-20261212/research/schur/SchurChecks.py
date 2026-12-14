"""Finite Schur identities on rational and synthetic inputs. Python 3 plus mpmath.
No actual zeta-zero list or arithmetic upper enters these checks.
"""
from fractions import Fraction as R
from math import comb
from itertools import combinations
import mpmath as mp
mp.mp.dps = 90
counts = {}

def check(k, ok):
    if not ok:
        raise ArithmeticError(k)
    counts[k] = counts.get(k, 0) + 1

def approx(k, a, b, tol=mp.mpf("1e-50")):
    check(k, abs(a-b) <= tol * max(1, abs(a), abs(b)))

def exact():
    for g in (R(1, 10), R(1), R(27, 4)):
        for t in (R(-2,3), R(0), R(7,3)):
            for a in range(-4,5):
                for b in range(-4,5):
                    det = g*a - b*b
                    signed = -a + b*b/g
                    check("predecessor determinant", -det/g == signed)
                    check("minimum", -a-2*b*t-g*t*t <= signed)
    for k in (3, 4, 9):
        for d in (0,1):
            weights = [R((-1 if j%2 else 1)*comb(2*k, k+j),4**k) for j in range(-k,k+1)]
            for r in range(2*k-2-d):
                val=sum(x*(j**(d+r))*(-R(1,4)-j*j) for j,x in zip(range(-k,k+1),weights))
                check("endpoint jets", val==0)
    for ids in combinations(range(10),5):
        den=[]
        for i in ids:
            v=1
            for j in ids:
                if i!=j:
                    v*=i-j
            den.append(v)
        vand=1
        for i,j in combinations(ids,2):
            vand*=j-i
        check("Vandermonde clears denominators", all(vand % d == 0 for d in den))
        check("fourth difference", sum(R(i**4+17*i**3-30*i+5,d) for i,d in zip(ids,den))==1)

def numerical():
    p=mp.mpc('.28','6.7')
    gamma=mp.im(p)
    c=[(2*mp.pi*i)**2 for i in (1,2,3)]
    def phase(t):
        return -2*mp.im(sum(mp.log(1+x/(p*p*t*t)) for x in c))
    A=-2*mp.im(p**-2)*sum(c)
    B=mp.im(p**-4)*sum(x*x for x in c)
    check("nonzero analytic correction", A*B!=0)
    def cube(y):
        t=mp.findroot(lambda x:x+phase(x)/gamma-y,y)
        return t**3
    for y in map(mp.mpf, ("1e3","1e5","1e8")):
        approx("phase correction", (phase(y)-A/y**2)*y**4, B, 10/y**2)
        approx("inverse cube correction", (cube(y)-y**3+3*A/gamma)*y**2,-3*B/gamma,100/y)
        approx("fourth derivative",mp.diff(cube, y, 4)*y**6, -360*B/gamma, 100/y)
    unit = mp.exp(mp.j*mp.mpf('1.234'))
    for d in (0,1):
        a=p**(d-7)*(p*p-mp.mpf('.25'))
        for b in (mp.mpc('.7','-.31'),mp.mpc('3.1','2.3'),a):
            r,s,t=[mp.re(unit*z) for z in (a*a,a*b,b*b)]
            approx("scaled quartet determinant",r*t-s*s,-mp.im(a*mp.conj(b))**2)
    for n in (10**5,10**9):
        x=mp.root(n,3)
        idx=[n+i for i in (1,2,4,6,7,9,10,12)]
        ys=[mp.root(i,3) for i in idx]
        w=[mp.fprod((x-z)/(y-z) for z in ys if z!=y) for y in ys]
        for j in range(len(ys)):
            approx("deleted cubic-root interpolation",sum(a*(y/x)**j for a,y in zip(w,ys)),1)
        err=abs(mp.cos(x)-sum(a*mp.cos(y) for a,y in zip(w,ys)))
        check("interpolation remainder",err<=mp.fprod(abs(x-y) for y in ys)/mp.factorial(len(ys)))
    for w in (mp.mpc('.1',11),mp.mpc('.15',17),mp.mpc('.4',23)):
        h=mp.pi/mp.im(w)
        for z in (w,mp.conj(w)):
            approx("high pair annihilator",1+mp.exp((z-mp.re(w))*h),0)
        t=mp.mpf('1e-5')
        approx("low site annihilator",1-mp.exp(-w*t)*mp.exp(w*t),0)
        check("surviving site",abs(1-mp.exp((p-w)*t))>t)
if __name__=="__main__":
    exact()
    numerical()
    for k,v in counts.items():
        print(k,v)
    print("PASS",sum(counts.values()),"finite controls only")

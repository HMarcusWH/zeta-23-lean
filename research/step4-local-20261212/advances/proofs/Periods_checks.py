"""Finite exact diagnostics for Periods.md. No Galois or period-ring data are simulated."""
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random
from math import gcd
import sympy as sp

def require(condition):
    if not condition:
        raise ArithmeticError("failed diagnostic")


def verify_cup():
    # Capitalized names for translates in the same fibre after transporting the h identity by g.
    a, ga_h, b, gb_h, v, gv, w, gw, g_hw = sp.symbols("a ga_h b gb_h v gv w gw g_hw")
    A = a+gv-v
    B = b+gw-w
    gB_h = gb_h+g_hw-gw
    differential = gv*gB_h-ga_h*g_hw-(v*(B+gB_h)-(a+ga_h)*g_hw)+(v*B-a*gw)
    require(sp.expand(differential-A*gB_h+a*gb_h) == 0)
    u, gu, fv, fw, gfw = sp.symbols("u gu fv fw gfw")
    bf, gbf = fw-w, gfw-gw
    fb = b+gfw-fw
    residual = fv*fb-a*gfw-(v*B-a*gw)-(gu*gbf-u*bf)
    three = (u-v)*B-(a+gu-u)*gbf+(fv-u)*fb
    require(sp.expand(residual-three) == 0)
    print("cup identities 2 exact symbolic expansions")


def verify_polarization():
    count = 0
    for p in (5, 7):
        mod=p*p
        for s in range(mod):
            if gcd(s*(s-1)*(s+1),mod) != 1:
                continue
            inv=pow(s,-1,mod)
            for x in range(mod):
                # If A-D=x then B-C=-x. The second polarization must force x=0.
                require(((inv*x-s*x)%mod == 0) == (x == 0))
                count += 1
    print("polarization",count,"tests over two finite local rings")


def verify_tilting():
    # Exhaust all scalar-valued pairs on (Z/9)^2. No freeness used in the proof.
    q=9
    vec=list(product(range(q),repeat=2))
    maps=[[sum(a*b for a,b in zip(y,z))%q for z in vec] for y in vec]
    count=0
    for A in maps:
        image=set(A)
        for B in maps:
            pairs=list(zip(A,B))
            threshold=sum(a==0 and b in image for a,b in pairs)
            bad={s%3 for s in range(q) if sum((s*a-b)%q==0 for a,b in pairs)>threshold}
            require(len(bad)<=1)
            count+=1
    print("tilting",count,"pairs on (Z/9)^2")


def vp(n,p):
    if n==0:
        raise ValueError("valuation of zero not finite")
    i=0
    while n%p==0:
        n//=p
        i+=1
    return i


def verify_cyclotomic_distances():
    count=0
    for p in (2,3,5,7):
        for n in range(1,6):
            order=p**n
            a=Q(1,(p-1)*p**(n-1))
            # The root closest to the point is indexed by 0 after translation.
            distances=[Q(1,(p-1)*p**(n-1-vp(i,p))) for i in range(1,order)]
            require(sum(distances)==n)
            for delta in (Q(1,71),Q(1,5),Q(7,3)):
                tot=delta+sum(min(delta,d-a) for i,d in enumerate(distances,1)
                              if (1+i)%p)
                require(delta<=tot<=delta+n)
                count+=1
    print("cyclotomic distance budgets",count,"exact layer checks")


def verify_gauss_and_mixed():
    rng=Random(124712)
    t=sp.symbols("x:3")
    for h in range(45):
        p=(2,3,5)[h%3]
        coeff=[[rng.randrange(1,7)*p**rng.randrange(4) for _ in range(3)] for _ in range(4)]
        f=sp.Poly(sp.prod(sum(a*b for a,b in zip(t,row)) for row in coeff),*t)
        require(min(vp(int(c),p) for c in f.coeffs())==sum(min(vp(c,p) for c in row)
                                                          for row in coeff))
    checked=0
    for h in range(250):
        p=(2,3,5)[h%3]
        n=1+h%4
        v=[[rng.randint(-6,6) for _ in range(n)] for _ in range(n)]
        a=sp.Matrix([[sp.Integer(p)**u*rng.choice([-1,1]) for u in row] for row in v])
        d=a.det()
        if d:
            num,den=map(int,d.as_numer_denom())
            require(vp(num,p)-vp(den,p)>=min(sum(v[i][j] for i,j in enumerate(perm))
                                              for perm in permutations(range(n))))
            checked+=1
    require(1+Q(10082,9990)<Q(201,100))
    print("Gauss 45 exact products, mixed determinant",checked,"nonsingular matrices, S34 threshold exact")


if __name__=="__main__":
    verify_cup()
    verify_polarization()
    verify_tilting()
    verify_cyclotomic_distances()
    verify_gauss_and_mixed()

"""Directed proof of Suzuki positivity for real 0<L<=79.1 after the stated zero inputs."""
from decimal import Decimal as D, localcontext, ROUND_HALF_EVEN
from math import factorial
from pathlib import Path
from fractions import Fraction as Q

def need(ok):
    if not ok:
        raise ArithmeticError('failed guard')

def up(a,b):
    return -((-a)//b)

# Ingham density constants, Chourasiya--Simonic arXiv:2507.15184v2 Cor.1 Table 1
B = (5069,6046,7077,8185,9387,10700,12110,13660,15350,17210,19310,21770,24830,29010,35350,46060)
H=3*10**12
S=10**40
T=10000
def exp_up(n,d):
    # Raise nonnegative argument by <= 2e-60, use correctly rounded exp.
    x=((D(n)/D(d))+D('1e-60')).exp()
    return int(x*S)+1

def masses():
    need(exp_up(2872,100)<S*H)
    need(exp_up(28730,1000)-S//10>H*S)
    need(exp_up(336,100)-2>28730*(S//1000))
    C=Q(28730,1000)
    c=Q(2872,100)
    out=[]
    for i in range(T//2):
        a=Q(3*(T-2*i),3*T-2*i)
        A=Q(B[(i*32)//T],1000)
        e=exp_up(32090*a.numerator,1000*a.denominator)
        m=2*C*C/H**2*(A*Q(e,S)/(2-a-(2+a)/c)+Q(16)/(2-2/c))
        out.append(up(m.numerator*S,m.denominator))
    return out

def tail(ms,n,d):
    r=exp_up(n,d*T)
    v=S
    total=4*ms[0]*S
    for m in ms:
        w=up(v*r,S)
        total+=2*m*(w-v)
        v=w
    return up(total*10**12,S*S)

# Integral lower bounds scaled by 10^12. Grid angles in units of 10^-4.
def cosm1_table():
    out=[]
    for j in range(31417):
        xx=j*j
        p=xx
        t=0
        for k in range(1,7):
            a=p*10**12
            b=10**(8*k)*factorial(2*k)
            t+=a//b if k%2 else -(up(a,b))
            p*=xx
        out.append(t)
    return out

# L coordinates scaled by 10^9, gamma coordinates by 10^6.
tau=6283185307179586 # |difference to 2 pi *10^15| < 1

def check_cell(a,b,bound,level=0):
    global leaves,maxdepth,gap
    mid=(a+b)//2
    lo=0
    for z in G:
        v=(z*mid)%tau
        # dist to 2*pi*Z, period roundoff <= 10000. Midpoint may be rounded down.
        ang=min(v,tau-v)-10000-z*(b-mid)-10*b
        if ang>0:
            lo+=2*C[ang//10**11]*10**12//((z+10)**2)
        if lo>bound+10**8:
            gap=min(gap,lo-bound)
            leaves+=1
            maxdepth=max(maxdepth,level)
            return
    if b-a<=1:
        raise ArithmeticError(('unresolved',a,b,lo,bound))
    check_cell(a,mid,bound,level+1)
    check_cell(mid,b,bound,level+1)

if __name__=='__main__':
    G=list(map(int,Path(__file__).with_name('guesses.txt').read_text().split()))
    need(len(G)==350 and max(G)<680*10**6)
    C=cosm1_table()
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_HALF_EVEN
        ms=masses()
        leaves=maxdepth=0
        gap=10**12
        lower=10
        for upper in [6000,6500,7000,7400,7600,7700,7750,7800,7830,7850,7860]+list(range(7861,7871))+[7880,7890,7900,7910]:
            bound=tail(ms,upper,100)
            check_cell(lower*10**7, upper*10**7,bound)
            print('end / 0.01',upper,'tail / 10^-12',bound,'leaves so far',leaves,flush=True)
            lower=upper
        print('max bisections',maxdepth,'minimum gap / 10^-12',gap)
        print('PASS 0.1 <= L <= 79.1 by directed interval cover')

"""K=3 proof checks. Integer box arithmetic, no tabulated zeta values."""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache

def check(condition):
    if not condition:
        raise ArithmeticError("certificate bound failed")

S = 10**38
def ceildiv(a,b): return -((-a)//b)
def box(x):
    if isinstance(x,I): return x
    x=F(x)
    return I(S*x.numerator//x.denominator,ceildiv(S*x.numerator,x.denominator))

class I:
    def __init__(self,l,h):
        check(l<=h)
        self.l,self.h=l,h
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,y):
        y=box(y)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __sub__(self,y):return self+(-box(y))
    def __mul__(self,y):
        y=box(y)
        p=[x*z for x in (self.l,self.h) for z in (y.l,y.h)]
        return I(min(p)//S,ceildiv(max(p),S))
    __rmul__=__mul__
    def __truediv__(self,n):
        check(isinstance(n,int) and n>0)
        return I(self.l//n,ceildiv(self.h,n))
    def upper(self):return max(-self.l,self.h)
    def lower(self):return max(0,self.l,-self.h)

class C:
    def __init__(self,x,y=0):self.x,self.y=box(x),box(y)
    def __add__(self,z):return C(self.x+z.x,self.y+z.y)
    def __sub__(self,z):return C(self.x-z.x,self.y-z.y)
    def __mul__(self,z):return C(self.x*z.x-self.y*z.y,self.x*z.y+self.y*z.x)
    def __truediv__(self,n):return C(self.x/n,self.y/n)
    def upper(self):return self.x.upper()+self.y.upper()
    def lower(self):return max(self.x.lower(),self.y.lower())

def log_ratio(x):
    check(0<=x<=F(1,3))
    y=box(x)
    a=y
    b=box(0)
    for k in range(45):
        b=b+a/(2*k+1)
        a=a*(y*y)
    check(3*S<3**91)
    return 2*b+I(0,1)

LOG2=log_ratio(F(1,3))
@lru_cache(None)
def logn(n):
    k=n.bit_length()-1
    return k*LOG2+log_ratio(F(n-2**k,n+2**k))

def ns(n,t):
    # n^(-1/2-it) by Taylor and ten squarings.
    u=-logn(n)*t/1024
    check(u.upper()<=S and 3*S<factorial(43))
    y=C(1)
    for j in range(42,0,-1):
        y=C(1)+(y*C(0,u))/j
    y=y+C(I(-1,1),I(-1,1))
    for j in range(10):
        y=y*y
    k=isqrt(S*S//n)
    return y*C(I(k,k+1))

N=256
bernoulli=[F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66),-F(691,2730)]
R=F(4*74**12,6**12*11*N**11)
check(R<F(1,10**12))
check(N+F(N,46)+1+sum(abs(a)*F(74**(2*j-1),factorial(2*j)*N**(2*j-1))
    for j,a in enumerate(bernoulli,1))+R<300)

def zeta(t):
    check(47<t<62)
    z=C(0)
    for n in range(1,N):
        z=z+ns(n,t)
    w=F(1,4)+t*t
    b=C(-N/(2*w)+F(1,2),-N*t/w)
    rise=C(1)
    for i in range(11):
        rise=rise*C(F(1,2)+i,t)
        if i%2==0:
            b=b+rise*C(bernoulli[i//2]/(factorial(i+2)*N**(i+1)))
    r=ceildiv(S*R.numerator,R.denominator)
    return z+b*ns(N,t)+C(I(-r,r),I(-r,r))

h=F(1,100000)
rem=300*(2*h)**2/(1-2*h)
check(rem<h/50)
for q in ("48.005150881","49.773832478","59.347044003","60.831778525"):
    t=F(q)
    v=zeta(t)
    diff=zeta(t+h)-v
    check(v.upper()*10**8<S)
    check(diff.lower()>S*h/2)
    print(q, "Rouche bounds pass")
check(F(1,10**8)+2*rem<h/2)
# Tail multiplied by the reciprocal of the selected low-zero weight.
T=3*10**12
ratio=F(4*10**66,T**6)
check(ratio<F(1,1000))
print("Tail ratio at most",ratio)

check(4*68**3<9**3*2**6*36)
check(400*2048**2*10**56<4*10**66)
check((1-ratio)*10**64>7*3*2048**2*10**56)
print("Uniform K=3 energy factor exceeds 10^(-64)")

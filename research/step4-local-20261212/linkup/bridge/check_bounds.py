"""Rational endpoint checks. No external data or zero enumeration."""
from fractions import Fraction as Q
from math import comb,isqrt,ceil
from collections import Counter
cnt=Counter()
def guard(name,ok):
    if not ok: raise ArithmeticError(name)
    cnt[name]+=1
def expbounds(x):
    y=Q(1)
    s=y
    for i in range(1,151):
        y*=x/i
        s+=y
    return s,s+y*x/(151-x)
scale=10**30
def floor_sqrt(x):
    x=Q(x)
    return Q(isqrt(scale**2*x.numerator//x.denominator),scale)
def up(x):return floor_sqrt(x)+Q(1,scale)
def ceil9(x):return str(ceil(x*10**9))+' / 1000000000'
H=3*10**12
guard('pi lower',16*sum(Q((-1)**k,(2*k+1)*5**(2*k+1)) for k in range(10))-Q(4,239)>Q('3.14159'))
guard('pi upper',16*sum(Q((-1)**k,(2*k+1)*5**(2*k+1)) for k in range(9))-4*(Q(1,239)-Q(1,3*239**3))<Q('3.142'))
guard('log2',expbounds(Q('.693147'))[1]<2<expbounds(Q('.694'))[0])
guard('Euler',sum(Q(1,j) for j in range(1,1025))-10*Q('.693147')<Q('.578'))
guard('total coefficients',expbounds(Q('2.531'))[1]<4*Q('3.14159'))
guard('elementary term',expbounds(Q('1.84'))[0]>2*Q('3.142'))
guard('real tail',expbounds(Q(29))[0]>H and expbounds(Q('26.9'))[0]*2*Q('3.14159')>H)
guard('real tail',Q(2,H)+Q(2,H-1)<Q('.01') and Q('26.91')/(H-1)<Q('9e-12'))
guard('zeta derivative',Q('.694')/4+Q('1.694')/2<Q('1.1'))
for v in [Q('.58'),Q('1.58')]:
    guard('kernel',v>Q('.32')*expbounds(v)[1])
guard('backward geometric sum',Q('1.59')*(expbounds(Q(1))[0]-1)>expbounds(Q(1))[1])
delta=Q('1.08e-17')
guard('local tail',34*Q('9e-12')/(Q('.32')*H**2)<delta**2)
C,c=Q('1.84'),Q('.047')
for j in range(1,52):
    a=2**(2*j)
    b=2**(3*j)
    d=j*Q('.694')
    M=C*(1-Q(a,b))/2**j + 2*c*(1-floor_sqrt(Q(a,b)))+2**j*ceil(d)*delta
    guard('J1',M<1)
    if j in (1,51):print('upper for 2^j J1 at',j,ceil9(M))
    if j==51:guard('final J1',M<Q('.970'))
    if j<=39:
        E=(C*up(Q(1,a)-Q(1,b))+c*up(d)+delta*up(Q('1.59')*b))**2
        guard('J2',E<j)
        if j in (1,39):print('upper for J2 at',j,ceil9(E))
        if j==39:guard('final J2',E<35)
# Euler transform of eta(1/2). The differences of 1/sqrt(n+1) are
# integrals against (1-e^-t)^k in [0,1] with a probability law.
n=40
v=Q()
for k in range(n):
    v+=sum((-1)**j*comb(k,j)*floor_sqrt(Q(1,j+1)) for j in range(k+1))/2**(k+1)
lo=v-Q(n,2*scale)
hi=v+Q(n,2*scale)+Q(1,2**n)
guard('square constant',Q('.539')<2-hi/(floor_sqrt(2)-1)<2-lo/(up(2)-1)<Q('.54'))
guard('energy rate',Q('.145')<Q('.539')**2/2 and (Q('.54')**2+c*c)/2<Q('.147'))
h,p=Q(5,2*H),24
x=Q('.642')
guard('sinc', x-x**3/6+x**5/120<Q('.60') and Q('.60')/Q('2.5')<Q('.245'))
guard('sinc',1-Q('3.14159')/Q('4.1')<Q('.245') and 1/Q('4.1')<Q('.245'))
guard('sinc',1/(1-h/2)-1<Q('.001'))
eps=Q('2.9e-24')
guard('tilt',p*h*h/(6*(1-p*h/2))+Q('9e-12')/4**p < eps)
guard('first cell',Q('1.578')/(1-p*h)<C)
guard('k',Q('3.14159')*8>expbounds(Q(3))[1] and Q('.5')+Q(3)>2*(Q('2.5')-Q('3.14159')/4))
# gamma_E > 1/2 by H_6 - log 7 > 1/2.
guard('gamma lower',sum(Q(1,j) for j in range(1,7))-Q('1.95')>=Q('.5') and expbounds(Q('1.95'))[0]>7)
guard('quartic',expbounds(Q(29))[1]<10**13 and 3+10*29>Q('9e-12')+eps*10**26 and 3>Q('9e-12')+4*eps)
for j in range(1,73):
    a=2**(2*j)
    b=2**(3*j)
    d=j*Q('.694')
    M=C*(1-Q(a,b))/2**j + 2*c*(1-floor_sqrt(Q(a,b)))+2**j*d*eps
    guard('tilted J1',M<1)
    if j==72:print('tilted upper for 2^j J1 at',j,ceil9(M))
    if j<=54:
        E=(C*up(Q(1,a)-Q(1,b))+c*up(d)+eps*up(b-a))**2
        guard('tilted J2',E<j)
        if j==54:print('tilted upper for J2 at',j,ceil9(E))
for label,count in sorted(cnt.items()):print(label,count)
print('PASS',sum(cnt.values()),'rational guards')

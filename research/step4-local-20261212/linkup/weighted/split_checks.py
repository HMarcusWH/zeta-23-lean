"""Small independent checks on the residual arithmetic and Gaussian detector."""
from fractions import Fraction as Q
import mpmath as mp
from collections import Counter
mp.mp.dps = 60
C=Counter()
def guard(name, ok):
    if not ok: raise ArithmeticError(name)
    C[name]+=1
def ramp(n,x):
    return max(0,Q(1,n)-Q(1,x))
def w(n,x):
    if x<=n<=2*x:return 2-2*Q(x,n)
    if 2*x<n<=4*x:return 4*Q(x,n)-1
    return 0
for x in [1,2,3,7,95,1000,1234]:
    for n in range(1,5*x+1):
        gap=3*ramp(n,2*x)-ramp(n,x)-2*ramp(n,4*x)
        guard('triangle',gap==-w(n,x)*Q(1,2*x))
def prime(n):return n>1 and all(n%d for d in range(2,int(n**.5)+1))
p=18481
for d,sign in [(9239,1),(341879,-1)]:
    guard('allowed',prime(p) and prime(d) and p%18480==1 and d%18480==9239)
    guard('split versus inert', pow(p,(d-1)//2,d)==sign%d)
    guard('residual prime weight',3840*(1+sign)-1==(7679 if sign==1 else -1))
for re in ['.55','.75','.95']:
    for im in [0,2,7,-4]:
        rho=mp.mpc(re,im)
        z=2**(rho-1)
        guard('transform',abs((3*z-1-2*z*z)-(1-z)*(2*z-1))<mp.mpf('1e-58'))
        T,s,r=mp.mpf('8'),mp.mpf('.4'),128
        a=rho-1
        exact=mp.exp(a*(T+s)+a*a*T/r)
        calc=mp.quad(lambda u: mp.exp(-u*u+a*(T+s+u*mp.sqrt(4*T/r)))/mp.sqrt(mp.pi),[-16,-4,0,4,16])
        guard('Gaussian',abs(calc-exact)<mp.mpf('1e-52'))
for k in sorted(C):print(k,C[k])
print('PASS',sum(C.values()),'component checks')

"""Reproduce the rational bounds in Weil.md. Python 3 standard library only."""
from fractions import Fraction as F

def require(test):
    if not test:
        raise ArithmeticError("failed inequality")

def exp_bounds(x):
    # e^x by power series, with geometric tail from degree 500
    term = acc = F(1)
    for k in range(1,501):
        term *= x/k
        acc += term
    require(0 < x < 500)
    return acc, acc + term*x/(501-x)

H = 3*10**12
# xi'/xi weighted tail
base = F(3,10**13)
require(exp_bounds(F(29))[0] > H)
require(2 * (1+F(100,H))**16 * H**14 * (F(29,2)+3+F(1,30))
        / (45*(H-100)**15) < base)
# Extra published inputs: KLN Table 1 and MT zero-free region
require(exp_bounds(F(30))[0]>2*H and exp_bounds(F(28))[1]<H)
require(F(17253,1000)+F(3186,28000) < 18)
require(exp_bounds(F(7,2))[0]>30)
require(exp_bounds(F(87,100))[1]<F(12,5))
require(exp_bounds(F(16,150)+F(4,15))[1]<2)
require(exp_bounds(F(383,100))[0]>46)
require(exp_bounds(F(383000000,5573412*30))[0]*F(102,1000)>1)
t=F(12,5)/46
dyadic=4*18*30**3*F(12,5)/H**2 * (F(102,1000)+t/(1-t)+1/((2**15-1)*(1-t)))
sharp = F(85,10**21)
require(dyadic + base / exp_bounds(F(383,10))[0] < sharp)
# Uniform estimates for the two intervals
require(F(27,10)**180 > 10**77)
require((1+F(2,H))**72 < F(3001,3000))
require((1+F(2,H))**72 / 2**72 + F(1,10**70) < F(1,10**21))
r = F(16,10**9)
require((F(10,8)+F(9,2))*r < F(1,10**7))
require((F(25,8)+F(191,16))*r*r+F(1,10**70) < F(5,10**15))
# After each step round UP in 1e-35 units
M = F(1)
margin=0
for n in [4]*9+[6]*3+[10]*2+[72]*8:
    curvature=M*M/8+M*F(1,10**7)+F(5,10**15)
    raw = F(4*n,3)*curvature + F(3002,1000*2**n)
    M = F(-((-raw*10**35)//1),10**35)
    margin+=4*n
require(M < F(1,10**12))
require(2*(margin+288+144) <= H*F(1,10**8))
require(96*(M+F(1,10**70))+F(3,10**21) < F(1,10**10))
require((M+5*r*F(1,10**10))**2/8-F(1,10**20) < -F(1,2*10**20))
print("final |B| upper under contrary assumption",float(M))
# Residual bounds, moment factors and exact aperture cost
require(F(1,100)+F(9,2)+F(191,8)*r+F(5,8)*2*(1+5*r) < 6)
require(F(1,2)+F(2*11**2+1,360**4)<F(51,100))
coef=F(11,256**2)*F(51,100)+r*(4-3*r)/(1-r)**2
require(coef < F(86,10**6))
for start,S in [(360,base),(383,sharp)]:
    end=start+F(1,10**8)
    E=exp_bounds(end/2)[1]
    K=end**4+1
    q=F(44,7)*K/(start*H)
    require(q*q<r and 2*r*F(1,10**8)/start<F(1,10**18))
    bound=F(101,100)*E*S*(2*K+1)/start * q**14 * (F(6,10**18)*F(51,100*64**2)+F(86,10**6)*q**4)
    require(bound<(F(264,100000) if start==360 else F(241,100000))<F(1,start-2))
    print("L >=",start,"physical cost <",float(bound),"<",1/(start-2))

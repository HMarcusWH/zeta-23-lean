"""Exact diagnostics for Mass, Sieve and Peak. These do not prove bounds on arithmetic families."""
from fractions import Fraction as F
import sympy as sp

def require(test):
    if not test:
        raise ArithmeticError("failed equality or bound")

# All lowercase letters below denote formal logarithms, except dimensions and exponents.
# el and tau denote sum log L_i and log(1-N^-k) respectively.
k, n, f = sp.symbols("k n f", integer=True, positive=True)
G, ell, rd, two, pi, fac, sumfac, el, tau, W, slack, H, H0, Mk, delta=sp.symbols(
    "G ell rd two pi fac sumfac el tau W slack H H0 Mk delta")
rho=n-1
m=2*n
h=m-1
r=k+h
P=h*(k+n)
u=rho*(2*k+2*rho+1)
d=rho*(k+rho)
require(sp.expand(k+n+2*d-P+2*rho)==0)
require(sp.expand(2*u-r**2+(k+1)**2+2*rho)==0)
LN=m*W+h*(G+rd-two-pi)-15*ell/2+slack
Mr=Mk+f*((P-h/2)*rd + sumfac-P*(two+pi))+el
V=f*(two-rd)
B=H0+f*u*G
A=H0+f*(k*LN+tau)+Mk
C=A+H
nuF=f*(u*G-k*LN)-d*V+f*rho*rd/2
packet=H0+2*f*u*G+A+f*(k*pi-fac-k*LN)+f*rd/2+k*V
o=k*pi-fac-((h-1)*two+P*pi-sumfac)
degree=f*(m*k*W-fac-sumfac+delta)
D0=2*C-degree-Mr
D1=B+C
ratio=packet+n*V-(D0+degree+f*o+2*(nuF-H))
require(sp.expand(ratio+f*tau-el)==0)
energy=f*(k*(G-15*ell/2+slack)-rho*h*G+(h/2-h*n)*rd+h*n*(two+pi)+fac-delta+tau)+H-el
require(sp.expand(D0-D1-energy)==0)
print("Symbolic power cancellation in Mass (2) and the pre-limit energy identity passed.")
require(11 < F(25,2) and F(18,4)+1-F(13,2)<0)
require(9*(1+F(64,15))*F(5,4)**2<75)
require(2*181+93==455 and 2001+455==2456)
require(F(699,100)+F(1,100)==7 and F(1199,100)+F(1,100)==12)
# Prove the polynomial inequality for n≥1 by substituting n=1+t.
t=sp.symbols('t')
require(all(c>=0 for c in sp.Poly((181*n**9-n-60*n**3*(n**6+2)).subs(n,1+t),t).all_coeffs()))
print("Energy slack, disk constant and sieve exponents passed.")
def up(x,N):
    x=F(x)
    return N*((x.numerator+N*x.denominator-1)//(N*x.denominator))
count=0
for j in range(1,81):
    V=2**j
    m=2**((j+2)//2)
    require(2*V<=m*m<=4*V)
    N=18480*3**9*m**22
    # Finite stand-in scales. Only exact rounding and constancy are tested.
    b=N*2**(j+30)
    bp=N*31
    for i in [0,1,7,143,878,9009]:
        a=V*b+i*N
        x=F(a,b)
        x1=F(a,bp)
        require(up(b*x,N)==a and up(a/x,N)==b and up(a/x1,N)==bp)
        require(x1/x==F(b,bp) and b<=a*bp)
        count+=1
print(count,"rational tests of the common weights and scale ratio passed.")

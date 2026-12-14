"""Exact controls for Ties, Quartic and Correction. Requires SymPy."""
from fractions import Fraction as F
import sympy as sp

def require(test):
    if not test: raise ArithmeticError("failed parity control")

# Exact moment ranks on the symmetry-adapted unit vectors (row signs omitted).
for k in range(3,81):
    for parity in [0,1]:
        orders = list(range(parity,7,2))
        A=sp.Matrix([[sum(j**(a+b) for j in range(-k,k+1))
                       for a in orders] for b in orders])
        require(A.det()>0)
print("156 exact parity moment determinants at K=3,...,80")

# Algebra of the even jet, its cross term, and the two pole corrections.
J=sp.Matrix([[1,sp.Rational(1,3)],[sp.Rational(1,3),sp.Rational(1,5)]])
v=sp.Matrix([sp.Rational(1,2),0])
w=sp.Matrix([-1,1])/2
require((v.T*J.inv()*v)[0]==sp.Rational(9,16))
require(2*(v.T*J.inv()*w)[0]==-3)
require(F(9,16)**2>3/F(314,100)**2)
require(16>F(3,2)*F(22,7)**2)
print("Jet inverse and strict signs of second corrections passed")

# Divide the projected Gram invariants by B and B^2. The complex amplitude
# A/B has modulus delta/|p|. At crossing x, exp(i gamma x) A/B = -i s delta/|p|.
# Compare coefficients after scaling all traces by h. Check eigenvalues by
# substitution into the exact characteristic polynomial, not a series sqrt.
q,D,t,C,d,s,sg,g=sp.symbols('q D t C d s sg g',real=True)
p=D+sp.I*g
def real(z):
    return sp.expand(z).as_real_imag()[0].expand()
def norm(z):
    return real(z*sp.conjugate(z))
a=1-2*C*q*p+2*q**2*p*(d*(p+1)-C**2)
b=1-2*D*C*q+2*D*q**2*(d*(D+1)-C**2)
# t is (L-x)/q. Trace divided by h before multiplication by the parity.
T=real(-sp.I*s*D*(1+sp.I*g*q*t-(g*q*t)**2/2)*a)
det=(D**2+g**2)*b**2-D**2*norm(a)
R=C**2-(2*D+1)*d
def trunc(z,order):
    z=z.expand()
    return sp.expand(sum(z.coeff(q,i)*q**i for i in range(order+1)))
require(trunc(det-g**2*(1-4*D*C*q-4*D*R*q**2),2)==0)
require(trunc(T-g*s*D*(q*t-2*C*q-2*D*C*q**2*t-2*R*q**2),2)==0)
E=-1+sg*s*D*q*t-D**2*q**2*t**2/2+2*D*(1-sg*s)*(C*q+D*C*q**2*t+R*q**2)
for sign in [1,-1]:
    for parity in [1,-1]:
        char=g**2*E**2-2*g*sg*T*E-det
        require(trunc(char.subs({s:sign,sg:parity}),2)==0)
    diff=E.subs({s:sign,sg:-sign})-E.subs({s:sign,sg:sign})
    root=2*C+2*(2*D+1)*(C**2-d)*q
    require(trunc(diff.subs(t,root),2)==0)
print("Gram determinant, both crossing directions, four characteristic polynomials and second-order roots passed")

# L=1/y, x=L-2C L^-3-D2 L^-6. Multiply the identity by y^4 before extraction.
y,D2=sp.symbols('y D2')
P=(1-(1-2*C*y**4-D2*y**7)**4).expand()
require(P.coeff(y,4)==8*C and P.coeff(y,7)==4*D2 and P.coeff(y,8)==-24*C**2)
print("Integer transition powers through L^-4 passed")


# Interpolation lemma. For degree d the tester polynomials are powers of
# binomial(n,d), integer-valued at all nodes though their leading coefficient is 1/d!.
from math import comb,factorial,prod
exponents={}
for deg in range(1,5):
    power=sum(i//deg for i in range(20))
    exponents[deg]=F(190,power)
    for nodes in [list(range(20)),[2*i+i*i for i in range(20)],[100+11*i+(i%3) for i in range(20)]]:
        matrix=sp.Matrix([[x**(i%deg)*comb(x,deg)**(i//deg) for i in range(20)] for x in nodes])
        vand=prod(x-y for i,x in enumerate(nodes) for y in nodes[:i])
        require(matrix.det(method="bareiss")*factorial(deg)**power==vand)
for deg in range(1,5):
    require(sum(exponents[j] for j in range(deg+1,5))+2*exponents[deg]<15)
require(sum(exponents.values())<15)
print("12 exact 20-node Vandermonde identities and denominator exponent checks passed")

"""Exact finite checks of the scalar identities and the eventual rank guard."""
from fractions import Fraction as F
import sympy as sp
n,D,V,H,R,delta,L,b,m,f,a,t,P,A,z,B = sp.symbols("n D V H R delta L b m f a t P A z B")
v=n*(H-R+L)
assert sp.expand(v+2*delta+D*b+D*(2*L-H)-((n+2*D)*L+2*delta+D*b-(D-n)*H-n*R))==0
assert sp.expand(v+2*delta+D*(3*L-H)-((n+3*D)*L+2*delta-(D-n)*H-n*R))==0
# A=#tops / #thick. f=P*A*t, P=phi(Q), t=#thick, ell=z
assert sp.cancel(24*(P*A*t)*a*z**4/(m*a*t)-24*P*A*z**4/m)==0
# b>=20, log b>=20, b>=x^99, f>=1, a>=xb>=b.
cost=1+(2+20+F(10,20*20**2)+F(5,20**4))/(1-F(4,20**2))
old=1+(3+20+F(10,20*20**2)+F(4,20**4))/(1-F(4,20**2))
assert cost<24 and old<25
print("PASS three scalar identities")
print("height guard",cost,"< 24")
print("long guard",old,"< 25")

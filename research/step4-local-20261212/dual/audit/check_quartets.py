"""Exact rational two-quartet illustration for Audit.md. Python 3.11+."""
from fractions import Fraction as Q
from math import factorial


def require(cond):
    if not cond:
        raise ArithmeticError("failed rational check")


def mul(z, w):
    a, b = z
    c, d = w
    return (a*c-b*d, a*d+b*c)


def norm2(z):
    return z[0]**2+z[1]**2


def div(z, w):
    c, d = w
    e = norm2(w)
    return mul(z, (c/e, -d/e))


def atan_bounds(d):
    lo = sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(20))
    return lo, lo+Q(1, 41*d**41)


def exp_bounds(x):
    require(0 < x < 8)
    lo = sum(x**k / factorial(k) for k in range(40))
    return lo, lo+2*x**40/factorial(40)


def verify_cutoff():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = Q(314159, 100000)*256, Q(314160, 100000)*256
    require(lo < 256*(16*a-4*d) < 256*(16*b-4*c) < hi)
    require(exp_bounds(lo/K)[0] > hi)
    require(exp_bounds(hi/(K+1))[1] < lo)


def packet(t):
    # Remove (2K)! (pi/L)^(2K) from A. At L=256 pi, 2 pi/L = 1/128.
    p = (Q(3,8), t)
    a, b = mul(p, p)
    den = p
    for j in range(1, K+1):
        den = mul(den, (a+Q(j,128)**2, b))
    h = div((a-Q(1,4), b), den)
    return mul(h,h), (-a, -b), norm2(p)


K = 120
if __name__ == "__main__":
    verify_cutoff()
    a, z, R = packet(Q(5))
    b, w, S = packet(Q(11,2))
    require(R < S)
    require(norm2(b)*S**(2*K)*10**16 < norm2(a)*R**(2*K))
    primary = norm2(a)
    sine_squared = z[1]**2 / R**2
    values = []
    for j in range(K+1):
        values.append(a[0]+b[0])
        a = mul(a,z)
        b = mul(b,w)
    for j in range(K-1):
        d = values[j]*values[j+2]-values[j+1]**2
        require(d < -primary*R**(2*j+2)*sine_squared/2)
    pos = sum(t>0 for t in values)
    neg = sum(t<0 for t in values)
    require(min(pos,neg) >= 55)
    print("PASS floor(L/log L) = 120 at L = 256 pi")
    print("PASS side/primary amplitude < 10^-8 for all 121 orders")
    print("PASS",neg,"negative and",pos,"positive orders")
    print("PASS 119 normalized determinants strictly below -sin(theta)^2/2")
    print("Two synthetic quartets only. No short-data identity or absolute -1 bound tested.")

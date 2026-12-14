"""Finite controls for Marked.md. No packages beyond Python's standard library."""
from fractions import Fraction as F
from itertools import product
from math import comb


def require(test, info=None):
    if not test:
        raise ArithmeticError(info or 'failed check')


def valuation(n, p):
    require(n > 0)
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def check_cycle():
    count = 0
    for i, j in product(range(-23, 24), range(1, 21)):
        if not i or abs(i) == j:
            continue
        r = F(i, j)
        s = 1 / r
        delta = 16 * (r - s) ** 2
        g2 = F(4, 3) * (r**2 - r*s + s**2)
        old = 4*g2 / (r * (r-s) / 3) - 16
        new = (4*g2 + 80*s*(s-r)) / ((1 + r*(r-s))/3) - 16
        require(new == -delta * old)
        require((48 + old + delta) * new == -4096)
        count += 1
    return count


def check_coefficients():
    # Bound (11) in doubled valuations, including j=i+1 in the ramified case.
    count = 0
    for p, e in product((13, 17, 19, 23, 31, 47, 127), (1, 2)):
        q = p**e
        Q = q - 1
        for i in range(260):
            if i >= 2:
                require(e*i - 2*valuation(1+i*Q, p) >= e)
            d = p+1+i*Q
            for j in range((d-2)//Q + 1):
                h = d-1-j*Q
                bound = 2 + e*i - 2*valuation(d,p) - 2*valuation(h,p) + e*(j == 1)
                required = e if (i>=2 or (i == 1 and e == 2)) else 0
                require(bound >= required, (p,e,i,j,h,bound))
                count += 1
    return count


def multiply(x, y):
    out = [0 for _ in range(len(x)+len(y)-1)]
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] += a*b
    return out


def hecke_polynomial(a, q, scale):
    # Count subspaces directly by dividing ordered independent frames by bases.
    def gaussian(i):
        num, den = 1, 1
        for h in range(i):
            num *= q**a - q**h
            den *= q**i - q**h
        require(num % den == 0)
        return num // den
    return [(-scale)**i * q**comb(i, 2) * gaussian(i) for i in range(a+1)]


def check_transfer():
    count = 0
    for q, n, k, A in product((4,9,25,169), range(1,10), range(1,6), (1,3,7)):
        for j in range(n+1):
            target = hecke_polynomial(n+k-j, q, A)
            source = hecke_polynomial(n-j, q, q**k * A)
            prefactor = [1]
            for i in range(k):
                prefactor = multiply(prefactor,[1,-A*q**i])
            require(target == multiply(prefactor,source))
            count += 1
    return count


def check_monic():
    count = 0
    for p, h, k, n0, j in product((3, 5, 13), (1, 2), (2, 4), (6, 8, 10), range(3)):
        q = p**(2*h)
        nj = n0+j*k
        for r in range(1,n0//2+1):
            prefactor = [1]
            for a,l in product(range(j+1),range(k)):
                prefactor = multiply(prefactor, [1,-q**l*p**(h*nj)*(a+1)])
            inverse = [1]
            for i in range(1,r+1):
                inverse.append(-sum(inverse[i-t]*prefactor[t]
                    for t in range(1,min(i+1,len(prefactor)))))
            require(multiply(prefactor,inverse)[:r+1] == [1]+[0]*r)
            for i in range(r+1):
                ci = F((-1)**(r+i)*inverse[r-i],q**(comb(r,2)-comb(i,2)))
                require(ci.denominator == 1)
                require(valuation(abs(ci.numerator),p) >= h*(r-i)*(nj-r-i+1))
                if i == r:
                    require(ci == 1)
                count += 1
    return count


if __name__ == '__main__':
    for name in (check_cycle, check_coefficients, check_transfer, check_monic):
        print(name.__name__, name())

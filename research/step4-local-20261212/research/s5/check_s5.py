"""Finite and synthetic checks of Divisibility.md and Gaussian.md.

Run with Python 3.11+ and mpmath 1.3.0. All combinatorial identities use
integer arithmetic. These experiments do not estimate the asymptotic limits.
"""
import cmath
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd, isqrt, pi, prod
import mpmath as mp

tests = Counter()


def check(label, cond):
    if not cond:
        raise ArithmeticError(label)
    tests[label] += 1


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def divisors_and_factors(n):
    factors, m = [], n
    for p in range(2, isqrt(n)+1):
        if p*p > m:
            break
        while not m % p:
            factors.append(p)
            m //= p
    if m > 1:
        factors.append(m)
    divs = {1}
    for p in factors:
        divs.update({p*d for d in divs})
    return divs, factors


def check_inversion():
    tab = {n: divisors_and_factors(n) for n in range(1, 1501)}
    for y in (1, 3, 10, 23):
        def my(n):
            fs = tab[n][1]
            return (-1)**len(fs) if len(set(fs)) == len(fs) and all(p > y for p in fs) else 0
        for q in range(1, 40):
            if not my(q):
                continue
            for n in range(1, 1500//q+1):
                target = my(q) * all(p <= y or not q % p for p in tab[n][1])
                lhs = sum(my(q*d) for d in tab[n][0])
                check('restricted divisor inversion', lhs == target)
    # Exact finite polynomial identity with complex integer weights.
    for y in (1, 2, 5, 11):
        for lo, hi in ((1, 100), (48, 123), (200, 290)):
            labels = {n: frozenset(tab[n][1]) for n in range(lo, hi) if my(n)}
            check_polynomial(labels, False)
            check_polynomial(labels, True)


def check_polynomial(labels, weighted):
    def coeff(n):
        return ((n % 11-5, n % 17-8) if weighted else (1, 0))

    def signed(n):
        sgn = (-1)**len(labels[n])
        a, b = coeff(n)
        return a*sgn, b*sgn

    lhs = Counter()
    rhs = Counter()
    coproduct = 0
    sums = defaultdict(lambda: [0, 0])
    for n, ps in labels.items():
        x, y = signed(n)
        for k in range(len(ps)+1):
            for qs in combinations(sorted(ps), k):
                a = sums[(prod(qs), k)]
                a[0] += x
                a[1] += y
        for m, pt in labels.items():
            r = len(ps.intersection(pt))
            z, w = signed(m)
            pair = x*z+y*w
            if gcd(m, n) == 1:
                coproduct += pair
            for k in range(r+1):
                lhs[k] += (-1)**k*comb(r,k)*pair
    for (q,k), (x,y) in sums.items():
        rhs[k] += (-1)**k*(x*x+y*y)
    for k in set(lhs)|set(rhs):
        check('marked pair coefficient', lhs[k] == rhs[k])
    check('coprime endpoint', sum(rhs.values()) == coproduct)
    check('raw endpoint', rhs[0] == sum(signed(n)[0] for n in labels)**2+
                                   sum(signed(n)[1] for n in labels)**2)


def sparse_true_labels():
    # A finite subset in a genuine complete shell. Never extrapolate it
    # to the count of all labels in the cell.
    Z = 2**120 - 1
    V = 2**119
    y = (Z-1).bit_length()**2
    s = isqrt(Z.bit_length()-2)+1
    check('literal complete shell', V**100 > Z**99 and 2*V <= Z+1 and y == 14400)
    labels = {}
    for start, k in ((31300, 8), (137000, 7)):
        pool = [p for p in range(start, start+1500) if prime(p)][:k+2]
        for qs in combinations(pool, k):
            n = prod(qs)
            if V <= n < 2*V:
                check('literal marked labels', min(qs)>y and len(set(qs)) == k)
                labels[n] = frozenset(qs)
    check('both signs tested', {len(ps) % 2 for ps in labels.values()} == {0, 1})
    check_polynomial(labels, True)
    for k in (0, 1, 4, 19, 53):
        check('permitted tree depth', 2*k < 119-s)
        H = V//2**(s+k)
        cells = defaultdict(dict)
        for n, fs in labels.items():
            cells[n//H][n] = fs
        for d in cells.values():
            check_polynomial(d, False)


def rate_checks():
    from fractions import Fraction as F
    for h in range(1, 51):
        delta = F(h, 100)
        for g in range(1, 25):
            gamma = F(g, 5)
            if gamma**2 < 2*delta:
                continue
            for sign in (-1, 1):
                x = delta**2-gamma**2-sign*delta*gamma
                check('complex variance damping', x <= -gamma**2/4 <= -delta/2)
        for k in range(34, 50):
            u = F(k,100)
            check('high marked layers power-small', 2*delta-(1+4*delta)*u <= 1-3*u < 0)


def analytic_checks():
    mp.mp.dps = 65
    variance = mp.mpc('3', '1.5')
    for x in (-5, -1, 0, 2, 6):
        actual = mp.exp(-x*x/(2*variance))/mp.sqrt(2*mp.pi*variance)
        for r in (0, mp.mpf('0.625')):
            def f(t):
                z = r+mp.j*t
                return mp.exp(-x*z+variance*z*z/2)/(2*mp.pi)
            numerical = mp.quad(f, [-16, -4, 0, 4, 16])
            check('complex Gaussian Mellin sign', abs(actual-numerical) < mp.mpf('1e-49'))
    z = mp.mpc('.79','1.75')
    primes = [p for p in range(47, 150) if prime(p)]
    for u in (-1, 0, 1, mp.j):
        X = [mp.power(p, -z) for p in primes]
        lhs = mp.fprod(1-2*mp.re(x)+(1-u)*abs(x)**2 for x in X)
        rhs = abs(mp.fprod(1-x for x in X))**2*mp.fprod(
            1-u*abs(x)**2/abs(1-x)**2 for x in X)
        check('two-variable Euler product', abs(lhs-rhs) < mp.mpf('1e-55'))
    for i in range(-10, 11):
        t = i*pi/11
        check('three positive directions', max(cmath.exp(1j*(t+2*pi*k/3)).real
              for k in range(3)) >= .5-1e-13)


if __name__ == '__main__':
    check_inversion()
    sparse_true_labels()
    rate_checks()
    analytic_checks()
    for label, count in sorted(tests.items()):
        print(f'{label}  {count}')
    print(f'PASS  {sum(tests.values())} finite checks')
    print('No asymptotic bound or Lean theorem certified by these tests.')

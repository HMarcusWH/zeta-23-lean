"""Exact controls for the exponents and rational mesh. These do not test RH."""
from bisect import bisect_right
from fractions import Fraction as Q
from math import ceil, isqrt

checks = 0


def check(ok):
    global checks
    if not ok:
        raise ArithmeticError("Bridge control failed after " + str(checks) + " checks")
    checks += 1


def exponents(delta):
    a, k = Q(1, 2) - delta, delta / 1000
    # In powers of X, with m = X^a.
    y, z, eta = 1 - 2*a*k, 1 + 2*a*k, -a*(1-k)
    check(y > 2*a and z < Q(201, 100)*a)
    check(-y/2 - eta == -delta)
    check(2*eta + y == 2*delta)
    check(-3*a < eta and -3*(1-a*k) < eta)
    gap = Q(1, 2) + eta / (1-a*k)
    check(gap == (delta + a*k/2) / (1-a*k))
    check(0 < gap < Q(1001, 1000)*delta)
    check(3+k-25 < -3 and 25-Q(201, 100) > 12)


def mesh(q, m):
    d = isqrt(m**3-1)+1
    cuts = []
    for j in range(m*m, q*m*m):
        left, right = Q(j, m*m), Q(j+1, m*m)
        u = ceil(Q(d*(d+1), j-d))

        def v(k):
            return Q((d+1)*(d+k), d*(d+k+1))

        check(u >= 2 and left*v(u-1) < right <= left*v(u))
        for k in range(u-1):
            check(v(k) == 1 + Q(k, d*(d+k+1)))
            check(v(k+1)-v(k) == Q(d+1, d*(d+k+1)*(d+k+2)))
            cuts.append(left*v(k))
        check(left*v(u-1)-cuts[-1] < right-cuts[-1] <= left*v(u)-cuts[-1])
    cuts.append(Q(q))
    return cuts


def phase_tests(q, m, low, high):
    # Toy primes above every numerator/denominator factor. No asymptotic
    # relation between the toy cutoff and the arbitrarily small delta is assumed.
    cuts = mesh(q, m)
    check(cuts[0] == 1 and cuts[-1] == q)
    widths = [b-a for a, b in zip(cuts, cuts[1:])]
    check(min(widths) > 2*q*Q(1, m**25))
    check(max(widths)*high < 1)
    check(2*high < m**13)
    for lift in [Q(1, q), Q(1), Q(q)]:
        for x in cuts:
            check((lift*x).denominator <= m**6)
    d = isqrt(m**3-1)+1
    max_k = ceil(Q(d*(d+1), m*m-d))
    check(max(q*m*m, d+max_k+1) < low)
    primes = [p for p in range(low, high+1)
              if all(p % j for j in range(2, isqrt(p)+1))]
    check(len(primes) > 20)
    for scale in [Q(1, low), Q(3, 2*high), Q(1, primes[0]),
                  cuts[len(cuts)//2]/primes[-1]]:
        occupied, near = set(), []
        for p in primes:
            t = p*scale
            while t >= q:
                t /= q
            while t < 1:
                t *= q
            i = bisect_right(cuts, t)-1
            check(0 <= i < len(widths) and i not in occupied)
            occupied.add(i)
            if min(t-cuts[i], cuts[i+1]-t) <= Q(q, m**25):
                near.append(p)
        check(len(near) <= 1)
    check(near == [primes[-1]])
    print("q, m, cells, toy primes", q, m, len(widths), len(primes))


for j in [1001, 2000, 10000, 10**6, 10**12]:
    exponents(Q(1, j))
phase_tests(2, 16, 521, 900)
phase_tests(3, 27, 2200, 3500)
# Leakage section 7. Use exact rational inequalities in all 57 blocks.
height = 3 * 10**12
for bits in range(41, 98):
    growth = Q(20 * 2**bits, height**2)
    circle = (23 + 15*Q(7, 10)*(bits+1))*(Q(32, 5) + Q(7, 20)*bits)
    check(growth + 2 + 2*circle < Q(63, 100)*bits**3)
print("Exact controls passed", checks)

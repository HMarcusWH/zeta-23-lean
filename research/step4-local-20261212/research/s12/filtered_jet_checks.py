"""Finite checks for FilteredJet.md. Python 3 and mpmath 1.3.

No all-height numerical statement is inferred. The allowed prime is a
coefficient example only. No zero avoidance for it is assumed or checked.
"""
from math import comb, gcd, isqrt, log
from fractions import Fraction
from bisect import bisect_left
import mpmath as mp
from collections import Counter

M, N, d = 18480, 3840, 9239
j = 4
a = Fraction(1, 2) + Fraction(1, 2 * j)
theta = Fraction(1, 2 * j)
b = Fraction(1, 2) + Fraction(1, j)
m = max(N + 6, d.bit_length() ** 3)
counts = Counter()


def check(label, assertion):
    if not assertion:
        raise ArithmeticError(label)
    counts[label] += 1


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def order(p):
    t = 1
    while pow(p, t, M) != 1:
        t += 1
    return t


def eta(p):
    x = pow(p, (d - 1) // 2, d)
    return -1 if x == d - 1 else x


def euler_coeff(n):
    # G is supported on n congruent to 1 modulo M.
    if n % M != 1 or n % d == 0:
        return 0
    rem, out = n, 1
    for p in range(2, isqrt(n) + 1):
        if p > isqrt(rem):
            break
        if rem % p == 0:
            power = 0
            while rem % p == 0:
                rem //= p
                power += 1
            f = order(p)
            t, u = divmod(power, f)
            if u:
                return 0
            out *= comb(N // f - 1 + t, t) * eta(p) ** power
    if rem != 1:
        if order(rem) != 1:
            return 0
        out *= N * eta(rem)
    return out


def exact():
    check("actual prime and progression", prime(d) and d % M == 9239)
    check("totient", sum(gcd(k, M) == 1 for k in range(1, M + 1)) == N)
    check("cutoff margin", a + theta * (1 - a) < b)
    for p in [13, 17, 19, 23, 29, d, 18481, 55441, 258721, 314161]:
        check("prime", prime(p) and gcd(p, M) == 1)
        f = order(p)
        k = N // f
        q = eta(p) ** f
        c = [comb(k - 1 + t, t) * q ** t for t in range(20)]
        for t in range(1, 20):
            twisted = sum(q ** u * c[t - u] for u in range(1, t + 1))
            check("twisted logarithmic derivative", f*t*c[t] == N * twisted)
            signed = sum((1-q**u)*c[t-u] for u in range(1,t+1))
            check("local cancellation", N*signed == N*sum(c[:t])-f*t*c[t])
            y = sum(comb(k-1+u,u)*c[t-u] for u in range(t+1))
            pred = (comb(k-1+t,t) if p == d else
                    comb(2*k-1+t,t) if q == 1 else
                    comb(k-1+t//2,t//2) if t % 2 == 0 else 0)
            check("nonnegative combined Euler coefficients", y == pred >= 0)
    for n, val in [(1, 1), (18481, N), (258721, -N),
                   (18481*258721, -N**2), (d**2, 0), (18481**2, comb(N+1, 2))]:
        check("actual coefficients", euler_coeff(n) == val)


def gamma_check():
    # Finite Euler polynomial through 2^20. Check the gamma kernel
    # transform by a shared real quadrature in shifted coordinates.
    mp.mp.dps = 65
    a0 = mp.mpf(a.numerator) / a.denominator
    numerator = [(mp.log(n), euler_coeff(n)) for n in range(1, 2**20+1, M)]
    s0 = mp.mpf("1.2")
    scale = s0 - a0
    v0 = m / scale
    width = mp.sqrt(m) / scale
    print("order", m, "nonzero coefficients through 2^20",
          sum(k != 0 for _, k in numerator))
    for t in ("0", "0.011", "-0.03"):
        it = mp.j * mp.mpf(t)
        s = s0 + it

        def gamma_term(x):
            v = v0 + width*x
            return mp.exp(m*mp.log(scale) - mp.loggamma(m)
                          + (m-1)*mp.log(v) - (scale+it)*v)*width

        integral = mp.quad(gamma_term, [-30, -10, -5, 0, 5, 10, 30])
        lhs = mp.fsum(c * mp.exp(-a0*r) * mp.exp((a0-s)*r)
                      for r, c in numerator) * integral
        rhs = mp.fsum(c * mp.exp(-s*r) for r, c in numerator) * (scale/(s-a0))**m
        check("gamma transform on finite polynomial", abs(lhs-rhs) < mp.mpf("1e-46"))


def center_multiplier():
    # Integrate the two gamma orders together at the actual order. Divide
    # both sides by the same positive profile at a fixed real abscissa.
    a0 = mp.mpf(a.numerator) / a.denominator
    r = 2*N+8
    for s0, t in ((".8","0"), ("1","0"), ("1.5","-.012")):
        s = mp.mpc(s0,t)
        scale = mp.re(s)-a0
        v0 = r/scale
        width = mp.sqrt(r)/scale

        def integrand(x):
            v = v0+width*x
            prefix = mp.exp(r*mp.log(scale)-mp.loggamma(r)+(r-1)*mp.log(v)-(s-a0)*v)
            return prefix*width*((r-1)/v+a0-1)
        integral = mp.quad(integrand, [-30,-10,-5,0,5,10,30])
        expected = (s-1)*(scale/(s-a0))**r
        check("combined center multiplier", abs(integral-expected)<mp.mpf("1e-46"))


def zeta_statistic():
    # The normalized discrepancy uses a triangular ramp with two pieces.
    for s in (mp.mpf("1"), mp.mpf("0"), mp.mpf(".7"),
              mp.mpc(".5", "14.1"), mp.mpc(".9", "-3.6")):
        val = mp.quad(lambda x: (2-2/x)*x**(s-1), [1,2])
        val += mp.quad(lambda x: (4/x-1)*x**(s-1), [2,4])
        target = (2*mp.log(2) if s == 1 else mp.log(2) if s == 0 else
                  (2**s-1)*(2**s-2)/(s*(s-1)))
        check("unrestricted ramp Mellin transform", abs(val-target) < mp.mpf("1e-54"))


def finite_list():
    # Directly enumerate the original progression before forming the ramps.
    h = 15
    X = 2**h
    pairs = []
    for n in range(1+M, h*X+1, M):
        p = next((p for p in range(2, isqrt(n)+1) if n%p == 0), n)
        k = n
        while k%p == 0:
            k //= p
        val = 1-eta(n)
        if k == 1 and val:
            pairs.append((n,val*log(p)))
    values = [sum(w*(1/l-1/x) for l,w in pairs if l <= x) - log(x)/N
              for x in range(X,h*X+1)]
    gap = max(abs(v-u) for u,v in zip(values, values[1:]))
    check("actual adjacent variation", gap < 1 / X)
    values.sort()
    size = values[-1]-values[0]
    for i in range(-10,111):
        target = values[0]+size*i/100
        k = bisect_left(values,target)
        chosen = min(values[max(0,k-1):k+1], key=lambda v:abs(v-target))
        check("projection inequality", min(values[-1],target)-gap <= chosen
              <= max(values[0],target)+gap)
    print("raw list",len(values), "weighted support", [n for n,_ in pairs],
          "largest adjacent variation", format(gap, ".9g"))


if __name__ == "__main__":
    exact()
    gamma_check()
    center_multiplier()
    zeta_statistic()
    finite_list()
    for name in sorted(counts):
        print(name, counts[name])
    print("PASS", sum(counts.values()), "checks")
    print("Finite identities only. No assertion about zeros or the geometric price.")

"""Exact finite controls for the integer recurrence and related identities."""
from fractions import Fraction as F
from math import comb, gcd, lcm, prod


def log_bounds(x):
    """Positive x >= 1. Bound 2 atanh((x-1)/(x+1)) from both sides."""
    assert x >= 1
    t = (F(x) - 1) / (x + 1)
    count = 48
    lo = 2 * sum(t**k / k for k in range(1, 2 * count, 2))
    return lo, lo + 2 * t**(2 * count + 1) / ((2 * count + 1) * (1 - t*t))


def atan_bounds(d):
    lo = sum(F((-1)**j, (2*j + 1) * d**(2*j + 1)) for j in range(10))
    return lo, lo + F(1, 21 * d**21)


def constants():
    # Machin's identity, with rational alternating-series enclosures.
    a, b = atan_bounds(5), atan_bounds(239)
    pi0, pi1 = 16*a[0] - 4*b[1], 16*a[1] - 4*b[0]
    assert F("3.14159") < pi0 < pi1 < F("3.14160")
    lo2, hi2 = log_bounds(2)
    assert F(".693") < lo2 < hi2 < F(".694")
    h = sum(F(1, n) for n in range(1, 1001))
    euler_hi = h - log_bounds(F(1000, 512))[0] - 9 * lo2
    assert euler_hi < F(".57772")
    log4pi_lo = 3 * lo2 + log_bounds(F("3.14159") / 2)[0]
    assert log4pi_lo > F("2.5309")
    assert 2 + euler_hi - log4pi_lo < F(".047")
    assert 2 * lo2 + log_bounds(F("3.14160") / 2)[1] < F("1.84")
    assert 3 * F("2.1") < 4 * (log4pi_lo - hi2)
    assert 8 < F("2.83")**2
    assert F("6.83") * F(".047") < F(".47") * lo2


def integer_recurrence(bound=16):
    # No floating point logarithms. A[2*n] has quadratic bit length.
    cap = bound**2
    levels = [1]
    aa = [1]
    for n in range(1, 2*cap + 1):
        aa.append(aa[-1] * levels[-1])
        levels.append(lcm(n, levels[-1]))
    running = 0
    direct = F(0)
    m = 1
    for n in range(1, cap + 1):
        running = running * levels[2*n - 2] * levels[2*n - 1] + aa[n]**4
        if n <= 36:
            direct += F(aa[n]**4, aa[2*n])
            assert running * direct.denominator == direct.numerator * aa[2*n]
        if n == m*m:
            assert running <= aa[2*n] << (m**3 // 2)
            m += 1
    assert m == bound + 1
    print("Integer comparisons through m =", bound,
          "final U bits", running.bit_length())


def squarefree_primes(n):
    return [p for p in range(2, n+1)
            if all(p % d for d in range(2, p))]


def lattice_patterns():
    primes = squarefree_primes(16)
    powers = {}
    for p in primes:
        q = p
        while q <= 16:
            powers[q] = p
            q *= p
    assert len(powers) == 10
    for mask in range(1 << len(powers)):
        chosen = {q: p for k, (q, p) in enumerate(powers.items()) if mask >> k & 1}
        d = [prod(p**(n//q) for q, p in chosen.items()) for n in range(17)]
        for n in range(2, 17):
            vals = []
            for j in range(1, n):
                unit = d[j]*d[n-j]
                assert d[n] % unit == 0
                mixed = comb(n, j)*unit
                assert mixed % d[n] == 0
                vals.append(mixed // d[n])
            assert gcd(*vals) == (1 if n in chosen else powers.get(n, 1))
    print("Degree 16 lattice patterns", 1 << len(powers))


def ramanujan(q, n, mu):
    g = gcd(q, n)
    return sum(d * mu[q//d] for d in range(1, g+1) if g % d == 0)


def finite_mean():
    # Check the periodic expansion and its energy using rational coefficients.
    # Any real divisor coefficients obey the diagonal identity of entropy §2.
    for qmax in [8, 10, 12, 16]:
        primes = squarefree_primes(qmax)
        period = prod(primes)
        mu = [0] + [0 if any(n % (p*p) == 0 for p in primes) else
                    (-1)**sum(n % p == 0 for p in primes)
                    for n in range(1, qmax+1)]
        weights = [mu[d]*(qmax - d) for d in range(qmax+1)]
        b = [sum(weights[d] for d in range(1, qmax+1) if n % d == 0)
             for n in range(period)]
        diag = F(0)
        full = F(0)
        for j in range(1, qmax//4 + 1):
            block = [(i, 1 if i > 2*j else -1) for i in range(j+1, 3*j+1)]
            full += F(sum(sum(s*b[(a+i) % period] for i,s in block)**2
                          for a in range(period)), j*j*period)
            for q in range(2, qmax+1):
                c = sum(F(weights[d], d) for d in range(q, qmax+1, q))
                diag += (c / j)**2 * sum(s*t*ramanujan(q, i-k, mu)
                                         for i,s in block for k,t in block)
        assert full == diag
    print("Exact Fourier means for four periods")


if __name__ == "__main__":
    constants()
    integer_recurrence()
    lattice_patterns()
    finite_mean()

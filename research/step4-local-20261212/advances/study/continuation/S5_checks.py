"""Finite integrity checks for S5.md. Requires Python 3 and mpmath.

The polynomial cutoff in the last test has finite endpoint regularity.
It checks normalization and sign only. It is not the Gevrey cutoff in the proof.
"""
from fractions import Fraction
from math import comb
from mpmath import mp


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def check_finite_identities():
    limit = 80
    mu = [0, 1]
    lam = [Fraction(0), Fraction(0)]
    # For exact checks substitute an arbitrary rational function for log n,
    # vanishing at 1, and its divisor inverse for Lambda.
    f = [Fraction(n * n - 1, n * n + 1) for n in range(limit + 1)]
    for n in range(2, limit + 1):
        mu.append(-sum(mu[d] for d in divisors(n) if d < n))
        lam.append(f[n] - sum(lam[d] for d in divisors(n) if d < n))
    for N in range(2, limit + 1):
        v = [Fraction((i + 2) ** 3, 1 + N * i) for i in range(N + 1)]
        w = [0] + [sum(v[i::i]) for i in range(1, N + 1)]
        assert sum(mu[i] * w[i] for i in range(1, N + 1)) == v[1]
        assert sum(lam[i] * w[i] for i in range(1, N + 1)) == sum(
            f[i] * v[i] for i in range(1, N + 1))
        assert sum(mu[i] * f[j] * w[i * j]
                   for i in range(1, N // 2 + 1)
                   for j in range(1, N // i + 1)) == sum(
                       lam[i] * w[i] for i in range(1, N + 1))
    print("79 integer horizons, three rational divisor identities each passed")


def check_multiplicity():
    # Truncated Taylor algebra in u = z - rho. Derivative coefficient in (8)
    # is (-1)^(r-1) (r-1)! times the coefficient of u^(r-1).
    from math import factorial
    for r in range(1, 21):
        # zeta(rho+u) = sum a_j u^j with a_0 to a_(r-1) zero
        a = [0] * r + [3, 4, 5]
        multiplier = [7 + k * k for k in range(r)]  # z^2(1-z)^3 X^z
        actual = (-1)**(r-1)*factorial(r-1)*sum(
            -multiplier[k]*(r-k)*a[r-k] for k in range(r))
        assert actual == (-1)**r * multiplier[0]*factorial(r)*a[r]
    print("multiplicity sign and factorial checked for orders 1 through 20")


def check_zero():
    mp.dps = 65
    rho = mp.zetazero(1)
    target = -(rho**2) * (1-rho)**3 * mp.zeta(rho, derivative=1)
    q = 14
    powers = [q*l-rho for l in range(q+1)]
    # eta(y)=(1-y^q)^q on 0<y<=1, zero for y>1.
    factors = [(-1)**l * comb(q, l)*p**2*(1+p)**3
               for l, p in enumerate(powers)]
    for X in [128, 512, 2048]:
        t = mp.mpc(0)
        for k in range(1, X + 1):
            y = mp.mpf(k) / X
            t += mp.log(k) * y**(-rho) * mp.polyval(factors[::-1], y**q)
        err = abs(t / X**rho / target - 1)
        print("first zero, X =", X, "relative error", mp.nstr(err, 8))
        if X == 2048:
            assert err < mp.mpf("1e-10")


if __name__ == "__main__":
    check_finite_identities()
    check_multiplicity()
    check_zero()

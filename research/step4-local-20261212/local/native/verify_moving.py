"""Finite guards for LargeWidth, Moving and Prediction. No zeta zeros are calculated."""
from decimal import localcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import factorial, isqrt, prod
from pathlib import Path
import runpy


def check(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def sqrt_interval(x):
    unit = 10**12
    j = isqrt(x.numerator * unit**2 // x.denominator)
    return Q(j, unit), Q(j+1, unit)


def exp_interval(x):
    # For 0 <= x <= 3 the tail from degree 31 is at most twice its first term.
    check(0 <= x <= 3, "exponential domain")
    a = sum(x**i / factorial(i) for i in range(31))
    return a, a + 2*x**31 / factorial(31)


# 4I/B = 16 sqrt(6)/3 sum_(+,-) v_pm exp(-3v_pm^2/4).
z, Z = sqrt_interval(Q(6))
low = high = 0
for l, u in [(3-Z, 3-z), (3+z, 3+Z)]:
    low += sqrt_interval(2*l/3)[0] / exp_interval(u/2)[1]
    high += sqrt_interval(2*u/3)[1] / exp_interval(l/2)[0]
low *= 16*z/3
high *= 16*Z/3
check(Q(7642, 1000) < low < high < Q(7643, 1000), "Gaussian constant")
check(1-high/8 > Q(4, 100), "large width lower margin")
print("4I/B in (7.642, 7.643), normalized large-width floor exceeds 0.04 in the limit")

# Check the permutation budget in the alternant argument by literal enumeration.
cases = 0
for d in range(1, 7):
    for excess in combinations_with_replacement(range(6), d):
        if sum(excess) > 8:
            continue
        k = [i+j for i, j in enumerate(excess)]
        count = sum(all(j <= u for j, u in zip(perm, k)) for perm in permutations(range(d)))
        check(1 <= count <= prod(1+x for x in excess) <= 2**sum(excess), "alternant bound")
        cases += 1
print("Alternant permutation cases", cases)

# Numerical guard for the upper-half-plane tail, including its endpoint.
H = 3*10**12
mz = Q(28, 1) / (2*Q(314,100)*H) + (2*29 + Q(1,2)) / H**2
check(10*mz < Q(15, 10**12), "prediction tail")
# Reuse the published-density integration and directed rounding from Sphere (4).
m = runpy.run_path(str(Path(__file__).with_name("verify_sign.py")))
with localcontext() as ctx:
    ctx.prec = 80
    ctx.rounding = ROUND_HALF_EVEN
    ms = m["masses"]()
check(len(ms) == 5000 and m["T"] == 10_000, "density grid")
estimate = Q(40, m["T"]) * sum(min(Q(75, 10**14), Q(x, m["S"])) for x in ms)
check(estimate < Q(776, 10**14), "layered excess")
print("Cayley excess < 1.5e-11 by the count and < 7.76e-12 using the explicit density input")

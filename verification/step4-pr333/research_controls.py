"""Finite exact regressions for research-extension algebra; not Lean proof evidence."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
import json

counts = Counter()


def require(name, condition):
    if not condition:
        raise ValueError(f"{name} failed at check {counts[name] + 1}")
    counts[name] += 1


def factors(n):
    p = 2
    result = []
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            result.append((p, e))
        p += 1
    if n > 1:
        result.append((n, 1))
    return result


def mu(n):
    if n == 0:
        return 0
    fs = factors(n)
    return 0 if any(e > 1 for _, e in fs) else (-1) ** len(fs)


def rough(y, n):
    return mu(n) if all(p > y for p, _ in factors(n)) else 0


for e, o in product(range(-16, 17), repeat=2):
    require("opposed_product", 4 * max(e, 0) * max(-o, 0) == max(max(e-o, 0)**2-(e+o)**2, 0))
    require("positive_part", abs(max(e, 0)-max(o, 0)) <= abs(e-o))
for f, r, d in product(range(-8, 9), repeat=3):
    n, g = max(abs(f), abs(r)), f-r
    cost = 2*n*abs(g)
    require("removal_cost", abs(max(f, 0)**2-max(r, 0)**2) <= cost)
    require("survivor_budget", max(f, 0)**2 <= max(max(r, 0)**2-d*d, 0)+d*d+cost)
for y in (0, 2, 3, 5, 11):
    for m, n in product(range(1, 41), repeat=2):
        if gcd(m, n) == 1:
            require("rough_multiplicativity", rough(y, m*n) == rough(y, m)*rough(y, n))
    for lo in range(1, 17):
        for size in (1, 3, 7, 12):
            s = list(range(lo, lo+size))
            fs = {u: rough(y, u) for u in s}
            N = s[-1]
            grouped = Counter()
            primitive = Counter()
            coprime_sum = 0
            for u, v in product(s, repeat=2):
                d = gcd(u, v)
                term = fs[u]*fs[v]
                grouped[d] += term
                require("common_divisor_indicator", sum(mu(k) for k in range(1, N+1) if u%k == v%k == 0) == int(d == 1))
                if d == 1:
                    coprime_sum += term
                    primitive[u*v] += 1
            require("gcd_partition", sum(grouped.values()) == sum(fs.values())**2)
            require("coprime_expansion", coprime_sum == sum(mu(k)*sum(fs[u] for u in s if u%k == 0)**2 for k in range(1, N+1)))
            require("primitive_grouping", coprime_sum == sum(rough(y, z)*mult for z, mult in primitive.items()))
for n in range(1, 241):
    fs = [p for p, _ in factors(n)]
    for z in range(-4, 6):
        rhs = sum((z-1)**sum(bits) for bits in product((0, 1), repeat=len(fs)))
        require("factor_count_expansion", z**len(fs) == rhs)
for xs in product(range(5), repeat=4):
    require("partition_count_square", sum(x*x for x in xs) <= sum(xs)**2)
# Exact rational integral upper for 1/k; the integral's log is not
# evaluated numerically. Also check the finite harmonic sum <= K-1.
for K in range(1, 101):
    require("harmonic_finite_bound", sum((Fraction(1, k) for k in range(2, K+1)), Fraction()) <= K-1)
print(json.dumps({"status": "FINITE_RESEARCH_CONTROLS_PASS", "checks": dict(counts), "total": sum(counts.values()), "proof_authority": False}, sort_keys=True))

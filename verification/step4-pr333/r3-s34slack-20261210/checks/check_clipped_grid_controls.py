#!/usr/bin/env python3
"""Exact rational diagnostics for R3 clipped grids; not a Lean theorem check.

At s=1/4 and Y=a^4, h=a^3 and T=a^6 are exact rational numbers.
Nonintegral rational a exercises genuine final-endpoint clipping.
Checks remain active under Python -O; no assert statement is used.
"""
from fractions import Fraction
import json

results = []

def check(name, passed):
    if not passed:
        raise RuntimeError("CONTROL_FAILURE: " + name)
    results.append({"name": name, "status": "PASS"})


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


def cover_certificate(grid, Y, T, h):
    return bool(grid) and grid[0] == Y and grid[-1] == T and all(
        Y <= x <= T for x in grid
    ) and all(Fraction(0) <= b - a <= h for a, b in zip(grid, grid[1:]))


for a in [Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(5, 2),
          Fraction(3), Fraction(7, 3), Fraction(4), Fraction(5)]:
    Y, h, T = a ** 4, a ** 3, a ** 6
    q = (T - Y) / h
    K = ceil_fraction(q)
    grid = [min(Y + j * h, T) for j in range(K + 1)]
    tag = "a=" + str(a)
    check(tag + ": admissible original closed window", Y >= 2 and Y <= T)
    check(tag + ": exact index identity", q == a ** 3 - a)
    check(tag + ": final endpoint and gap coverage", cover_certificate(grid, Y, T, h))
    check(tag + ": strict exact count", K + 1 < q + 2)
    check(tag + ": strict polynomial count", K + 1 < h + 2)
    # The proof uses j=ceil((x-Y)/h). Exercise all mesh points and midpoints.
    probes = sorted(set(grid + [(u + v) / 2 for u, v in zip(grid, grid[1:])]))
    for x in probes:
        j = ceil_fraction((x - Y) / h)
        z = grid[j]
        if not (0 <= j <= K and x <= z <= T and z - x <= h):
            raise RuntimeError("CONTROL_FAILURE: " + tag + ": right sample certificate")
    check(tag + ": right sample certificate", True)
    dropped = grid[:-1]
    check(tag + ": reject missing last endpoint", not cover_certificate(dropped, Y, T, h)
          and all(z < T for z in dropped))
    if q.denominator != 1:
        raw = [Y + j * h for j in range(K + 1)]
        check(tag + ": reject unclipped out-of-window endpoint",
              raw[-1] > T and not cover_certificate(raw, Y, T, h))

print(json.dumps({
    "scope": "EXACT_RATIONAL_GRID_DIAGNOSTICS_ONLY",
    "s": "1/4",
    "case_count": 8,
    "control_count": len(results),
    "results": results,
    "candidate_compilation": "NOT_ESTABLISHED_BY_THIS_SCRIPT",
    "arithmetic_population": "OPEN",
    "proof_acceptance": False,
    "independent_supplier_admitted": False,
}, indent=2, sort_keys=True))

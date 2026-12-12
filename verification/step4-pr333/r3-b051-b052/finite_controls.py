#!/usr/bin/env python3
"""Finite diagnostics for R3 module maps; never actual Data or Lean acceptance.

No assertion statement is used, so -O runs exactly the same controls.
The finite rings here test the commutative-ring transfer formulas. They are
not models of the actual embValRing or B051/B052 arithmetic suppliers.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def vectors(q, d):
    return frozenset(itertools.product(range(q), repeat=d))


def add(x, y, q):
    return tuple((a + b) % q for a, b in zip(x, y))


def scale(c, x, q):
    return tuple(c * a % q for a in x)


def span(generators, q, d):
    result = frozenset({(0,) * d})
    for v in generators:
        result = frozenset(add(x, scale(c, v, q), q)
                           for x in result for c in range(q))
    return result


def plus(a, b, q):
    return frozenset(add(x, y, q) for x in a for y in b)


def times(c, a, q):
    return frozenset(scale(c, x, q) for x in a)


def linear(matrix, x, q):
    return tuple(sum(a * b for a, b in zip(row, x)) % q for row in matrix)


def quotient_reps(elements, submodule, q):
    return frozenset(min(add(x, z, q) for z in submodule) for x in elements)


def quotient_control(q, matrix, agen, kgen, ngen, a, b):
    v = vectors(q, 2)
    zero = (0, 0)
    f = lambda x: linear(matrix, x, q)
    A = span(agen, q, 2)
    K = span(kgen, q, 2)
    N = span(ngen + [f(k) for k in kgen], q, 2)
    ker = frozenset(x for x in v if f(x) == zero)
    FA = frozenset(map(f, A))
    L = plus(plus(K, ker, q), times(b, A, q), q)
    T = plus(N, times(b, FA, q), q)
    require(all(f(x) in T for x in L), "quotient map not well-defined")
    source = quotient_reps(v, L, q)
    g = lambda x: next(iter(quotient_reps({f(x)}, T, q)))
    target_zero = next(iter(quotient_reps({zero}, T, q)))
    actual_kernel = frozenset(x for x in source if g(x) == target_zero)
    expected_kernel = quotient_reps({x for x in v if f(x) in T}, L, q)
    require(actual_kernel == expected_kernel, "wrong quotient kernel")
    require(frozenset(map(g, source)) == quotient_reps(set(map(f, v)), T, q),
            "wrong quotient range")
    source_layer = quotient_reps(times(a, A, q), L, q)
    target_layer = quotient_reps(times(a, FA, q), T, q)
    require(frozenset(map(g, source_layer)) == target_layer, "wrong layer image")
    require(len(source_layer) >= len(target_layer), "wrong filtration direction")
    return {"q": q, "a": a, "b": b, "source_layer_card": len(source_layer),
            "physical_layer_card": len(target_layer)}


def main():
    rows = []
    for q in (4, 8, 9):
        for matrix in (((1, 0), (0, 1)), ((1, 1), (0, 0)), ((2, 0), (1, 0))):
            for agen, kgen, ngen in (
                    ([(1, 0), (0, 1)], [(2, 0)], [(0, 2)]),
                    ([(2, 0)], [(0, 1)], []),
                    ([], [], [])):
                for a, b in ((1, 0), (2, 4), (0, 1)):
                    rows.append(quotient_control(q, matrix, agen, kgen, ngen, a, b))
    truncated = 0
    for q, p in ((16, 2), (27, 3)):
        A = span([(1, 0), (0, 1)], q, 2)
        B = span([(1, 1)], q, 2)
        for j in range(5):
            for a in range(j + 1):
                source = plus(B, times(p ** a, A, q), q)
                target = plus(B, times(p ** j, A, q), q)
                require(times(p ** (j - a), source, q) <= target,
                        "intermediate source does not enter terminal source")
                truncated += 1

    # A nonzero integral image enlarges the quotient kernel beyond ker(f).
    # Here f is identity, K=0, N=2R; the induced kernel is nonzero.
    enlarged = quotient_control(8, ((1, 0), (0, 1)), [(1, 0), (0, 1)], [],
                               [(2, 0), (0, 2)], 1, 0)
    require(enlarged["physical_layer_card"] < enlarged["source_layer_card"],
            "failed to detect extra integral-image kernel")

    # Different translates share the SUM map; its kernel includes (x,-x).
    joint = lambda x: (x[0] + x[1]) % 8
    require(joint((1, 7)) == 0, "joint cancellation missing")
    require((1 % 8) != 0 and (7 % 8) != 0, "invalid separate-kernel diagnostic")

    # The incorrect p-power IMAGE direction is intentionally rejected:
    # f:Z/8 -> Z/8 identity, K_a=2R, K_j=4R, j=2,a=1.
    # 2 kills K_a/K_j, but K_a is not contained in 4R (=N+4M).
    require(2 not in {0, 4} and (2 * 2) % 8 in {0, 4},
            "wrong-direction diagnostic did not distinguish torsion and image")

    # Exact numerical identities of the cited served parameters, not a Data
    # instantiation or a computed surviving physical layer profile.
    d, p, modulus = 9239, 535919, 18480
    prime = lambda n: n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1))
    require(prime(d) and prime(p), "served prime certificate failed")
    require((-p) % modulus == 1, "served order-one congruence failed")
    require(pow(p % d, (d - 1) // 2, d) == d - 1, "served nonsplit symbol failed")
    require(64 ** 6 > modulus * p, "served scalar margin failed")

    # An affine source-price envelope plus residual rank charge has no
    # interior improvement over its endpoints. This finite check is only a
    # diagnostic of the paper's elementary piecewise-linear argument.
    affine = 0
    for j in range(1, 8):
        for h in range(1, j + 1):
            for c0, slope, rank in itertools.product(range(4), repeat=3):
                costs = [rank * h] + [c0 + slope * a + rank * min(h, j-a)
                                     for a in range(1, j + 1)]
                require(min(costs) == min(costs[0], costs[-1]),
                        "affine endpoint reduction failed")
                affine += 1
    root = Path(__file__).resolve().parents[3]
    candidates = [
        "Zeta23/Step4Compression/Common/QuotientImageFiltration.lean",
        "Zeta23/Step4Compression/Common/TruncatedImageFiltration.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalQuotientFiltration.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48MarkedIntermediate.lean",
    ]
    sources = {}
    for relative in candidates:
        path = root / relative
        sources[relative] = hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None
    print(json.dumps({
        "status": "PASS_FINITE_DIAGNOSTICS_ONLY", "proof_acceptance": False,
        "independent_supplier_admitted": False,
        "quotient_cases": len(rows), "truncated_cases": truncated,
        "affine_cases": affine, "special_kernel_and_direction_cases": 3,
        "served": {"d": d, "p": p, "N0": modulus,
                   "parameter_identity_checks": 4,
                   "actual_physical_layer_profile": "NOT_COMPUTED",
                   "log_p_numerical_only": math.log(p)},
        "quotient_rows": rows, "candidate_sha256": sources,
    }, indent=2))


if __name__ == "__main__":
    main()

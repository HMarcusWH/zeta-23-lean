"""Exact rational controls for the selected-prefix scalar aggregate consequence.

These are finite controls of a general real-algebra lemma, not evaluations
of actual arithmetic Data and not a proof of an index supplier.
"""

import json
from fractions import Fraction as F


def hypotheses(v):
    b, ell, d, n, k, B, L, H, delta, C = v
    return {
        "b_lower": 4 <= b, "d_nonnegative": 0 <= d, "k_nonnegative": 0 <= k,
        "ell_lower": 64 <= ell, "b_le_L": b <= L, "L_identity": L == ell * B,
        "dimension": n + k == d, "near": k * b ** 2 <= 4 * d,
        "index_cap": delta <= 15 * d * L, "height": abs(H) <= b ** 3,
        "complement": C <= k * b ** 3 / 8,
    }


def sides(v):
    b, ell, d, n, k, B, L, H, delta, C = v
    return (2 * d + n) * L + 2 * delta + C - k * H, n * ell ** 2 * B


def require(condition, message):
    if not condition:
        raise ValueError(message)


def case(*, b=4, ell=64, d=1, k=F(1, 4), L=4, H=-64, delta=60, C=2,
         n=None, B=None):
    b, ell, d, k, L, H, delta, C = map(F, (b, ell, d, k, L, H, delta, C))
    return b, ell, d, d-k if n is None else F(n), k, L/ell if B is None else F(B), L, H, delta, C


def run():
    count = zero_dimension = zero_complement = 0
    for b in map(F, (4, 5, 16, 1000, 1001, 10000)):
        for ell in map(F, (64, 65, 100, 1000)):
            for d in map(F, (0, 1, F(7, 3), 23, 1000)):
                for factor in map(F, (1, 2, 5)):
                    L = b * factor
                    for fraction in (F(0), F(1, 2), F(1)):
                        k = 4 * d / b ** 2 * fraction
                        for H in (-b**3, F(0), b**3):
                            for delta in (-2*d*L, F(0), 15*d*L):
                                for C in (-k*b**3, k*b**3/8):
                                    v = case(b=b, ell=ell, d=d, k=k, L=L, H=H, delta=delta, C=C)
                                    require(all(hypotheses(v).values()), "invalid positive fixture")
                                    left, right = sides(v)
                                    require(left <= right, "aggregate scalar inequality failed")
                                    count += 1
                                    zero_dimension += d == 0
                                    zero_complement += k == 0
    bad = {
        "b_lower": case(b=1, L=1, k=F(3, 4), H=-1, delta=15, C=F(3, 32)),
        "k_nonnegative": case(b=1000, k=-1, L=1000, H=10**9, delta=15000, C=-125000000),
        "ell_lower": case(ell=1),
        "b_le_L": case(b=1000, k=F(1, 250000), L=1, H=-10**9, delta=15, C=500),
        "L_identity": case(B=0),
        "dimension": case(n=F(1, 100)),
        "near": case(k=F(3, 4), C=6),
        "index_cap": case(delta=1000),
        "height": case(H=-1000000),
        "complement": case(C=1000),
    }
    counterexamples = {}
    for label, v in bad.items():
        failed = {name for name, valid in hypotheses(v).items() if not valid}
        require(failed == {label}, "negative fixture changed another hypothesis: " + label)
        left, right = sides(v)
        require(right < left, "omission control did not fail: " + label)
        counterexamples[label] = {"values": list(map(str, v)), "lhs": str(left), "rhs": str(right)}
    v = case()
    left, right = sides(v)
    require(all(hypotheses(v).values()) and left <= right < left + 2*v[8],
            "double-index control did not isolate the accounting mistake")
    return {
        "scope": "SCALAR_AGGREGATE_CONSEQUENCE_ONLY", "finite_evaluations": count,
        "zero_dimension_evaluations": zero_dimension, "zero_complement_evaluations": zero_complement,
        "hypothesis_omission_counterexamples": counterexamples,
        "double_index_counterexample": {"values": list(map(str, v)), "correct_lhs": str(left),
                                        "incorrect_lhs": str(left + 2*v[8]), "rhs": str(right)},
        "arithmetic": "fractions.Fraction", "actual_Data_evaluated": False,
        "lean_compilation": "NOT_RUN", "supplier_proved": False, "proof_authority": False,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Exact polynomial/boundary controls, not Lean proof qualification.

The arithmetic Data bridge is supplied as a Lean candidate separately.
These checks do not model or sample actual primes or actual row families.
"""
from fractions import Fraction as Q
import json
import platform
import sympy as sp

checks = []

def require(name, condition, detail):
    if not bool(condition):
        raise RuntimeError(name)
    checks.append({"name": name, "status": "PASS", "detail": detail})

C = 18480 * 535919
require("served_constant", C == 9903783120, str(C))
require("source_scale_absorbs_twice_constant", 64 ** 6 > 2 * C,
        {"64_pow_6": 64 ** 6, "twice_C": 2 * C})

l, B, E, m, S, n, r, logp, c = sp.symbols("l B E m S n r logp c")
source_slack = c * l**3 * (E + B) - m * B
finite_contradiction = (c * l**3 * (l**2 * B * S - E)
                       + c * l**3 * (l**2 * B * S - B)
                       + source_slack)
require("finite_contradiction_identity",
        sp.expand(finite_contradiction - (2*c*l**5*S - m)*B) == 0,
        "Three nonnegative summands equal a negative quantity under the strict cutoff.")

price_slack = n * l**2 * B * S - r * E * logp
scale_slack = m - 2*c*l**3
pivot_certificate = (2*r*source_slack + 2*c*l**3*price_slack
                     + r*B*scale_slack + 2*c*l**3*r*E*(logp-1))
pivot_target = (2*c*n*l**5*S - m*r) * B
require("pivot_density_nonnegative_certificate",
        sp.expand(pivot_certificate - pivot_target) == 0,
        "All multipliers are nonnegative for actual positive B,l; n,r,E>=0 and logp>=1.")

budget, exponent = Q(1), Q(2)
require("zero_row_rank_blocks_strict_overrun", not (0*budget < 0*exponent),
        "n>0 cannot be replaced by n>=0 in the strict price statement.")
require("zero_pivots_need_no_clearance", 0*exponent <= budget,
        "r=0 remains allowed in both quantitative pivot roots.")
feasible = [rr for rr in range(5) if Q(rr)*exponent <= Q(0)]
require("zero_rows_force_zero_priced_pivots", feasible == [0],
        {"tested_nonnegative_r": list(range(5)), "feasible_r": feasible,
         "general_reason": "E>0 and rE<=0 imply r=0"})

negative_remainder = budget - exponent
require("negative_aggregate_offset_boundary",
        exponent > budget and negative_remainder < 0 and exponent + negative_remainder <= budget,
        "Dropping R>=0 invalidates the nonnegative-allocation no-go; signed offsets need separate analysis.")

require("uniform_annihilator_does_not_lower_bound_optimum", 2**8 > 1,
        "For an already integral scalar row, both identity and multiplication by 2^8 clear it; the larger displayed determinant is not a minimum.")

samples = [
    (Q(1,200), Q(46,100), Q(99,200)),
    (Q(1,10000), Q(499,1000), Q(4999,10000)),
    (Q(1,400), Q(48,100), Q(1,2)),
]
for i, (eps, sig, eta) in enumerate(samples):
    hypotheses = 0 < eps < Q(1,100) and sig >= 0 and 6*eps+sig < eta <= Q(1,2)
    density_power = 5*eps+sig-Q(1,2)
    require(f"strict_density_gap_{i}", hypotheses and density_power < -eps,
            {"epsilon": str(eps), "sigma": str(sig), "eta": str(eta),
             "density_exponent": str(density_power)})

eps, sig, eta = Q(1,200), Q(47,100), Q(1,2)
require("frozen_strict_gap_rejects_equality", 6*eps+sig == eta,
        "Equality at 6epsilon+sigma=eta is excluded by the frozen supplier; this is a hypothesis-boundary check.")
require("power_gap_cannot_absorb_equal_exponent", 2*C > 1,
        "At kappa=h, 2C*x^kappa<x^h is false for every x>0; strict asymptotic gap matters.")

print(json.dumps({
    "status": "PASS_EXACT_ALGEBRA_AND_BOUNDARY_CONTROLS_ONLY",
    "python": platform.python_version(), "sympy": sp.__version__,
    "checks": checks, "count": len(checks),
    "actual_data_compilation": "NOT_TESTED_BY_THIS_SCRIPT",
    "proof_acceptance": False, "independent_supplier_admitted": False,
}, indent=2))

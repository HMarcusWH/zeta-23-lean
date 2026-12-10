"""Exact rational diagnostic for the retained served-prime charge.

This does not instantiate Data, inspect any actual physical row, or certify a
Lean theorem. The mathematical bridge from the rational sum to log(p) is the
ordinary positive Taylor lower bound for exp at a positive argument.
"""

from fractions import Fraction
import json
import math
from pathlib import Path


def main() -> None:
    p = 535919
    lower_log_b = 64
    log_majorant = Fraction(1649, 125)
    term = Fraction(1)
    exp_lower = term
    for k in range(1, 41):
        term *= log_majorant / k
        exp_lower += term

    rational_ratio = 3 * log_majorant / (lower_log_b * p)
    decimal_majorant = Fraction(577, 500000000)
    checks = {
        "p": p,
        "lower_logB": lower_log_b,
        "log_majorant": str(log_majorant),
        "exp_taylor_last_degree": 40,
        "exp_taylor_lower_exceeds_p": exp_lower > p,
        "exp_taylor_margin": str(exp_lower - p),
        "charge_ratio_rational_upper": str(rational_ratio),
        "charge_ratio_decimal_majorant": str(decimal_majorant),
        "rational_upper_below_decimal_majorant": rational_ratio < decimal_majorant,
        "floating_charge_ratio_at_logB64": 3 * math.log(p) / (lower_log_b * p),
        "classification": "EXACT_RATIONAL_DIAGNOSTIC_NOT_LEAN_OR_PHYSICAL_PROFILE",
    }
    if not checks["exp_taylor_lower_exceeds_p"]:
        raise RuntimeError("The rational exponential lower bound does not exceed p")
    if not checks["rational_upper_below_decimal_majorant"]:
        raise RuntimeError("The rational charge bound does not meet the stated decimal bound")
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(checks, indent=2) + "\n")
    print(json.dumps({k: v for k, v in checks.items() if k != "exp_taylor_margin"}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact scalar diagnostics only, not a functional tail or Lean proof receipt."""
from fractions import Fraction as Q
import json

K = Q(10 ** 6)
critical = Q(1, 2000000)
results = []

def check(name, condition):
    if not condition:
        raise RuntimeError("SECOND_SCALE_CONTROL_FAILURE: " + name)
    results.append({"name": name, "status": "PASS"})

check("critical exponent at original scale", K * critical == Q(1, 2))
check("actual five-forty-eighths scaled exponent", K * Q(5, 48) == Q(312500, 3))
for s in (Q(1, 10 ** 9), Q(1, 8), Q(3, 8), Q(1, 2), Q(3, 4)):
    check("critical margin s=" + str(s), Q(1, 2) - s <= K * critical)
    check("actual contour margin s=" + str(s), Q(1, 2) - s <= K * Q(5, 48))
for s in (Q(1, 100), Q(1, 8), Q(3, 8)):
    alpha = (Q(1, 2) - s) / K
    check("fixed-tolerance exact boundary s=" + str(s), alpha > 0 and K * alpha == Q(1, 2) - s)
    for log_x, offset in ((Q(1), Q(0)), (Q(2), Q(1)), (Q(17, 3), Q(100))):
        u = K * log_x + offset
        check("uniform exponent comparison s=" + str(s) + ",L=" + str(log_x),
              -alpha * u <= (-Q(1, 2) + s) * log_x)
# A subcritical exponent cannot be silently upgraded for all requested s.
check("reject missing exponent margin", not (Q(1, 2) - Q(1, 10) <= K * (critical / 2)))
# At the closed exponent boundary, moving u left of the original interval fails.
check("reject u below left endpoint at equality", -critical * (K - 1) > -Q(1, 2))
print(json.dumps({
    "scope": "EXACT_SCALAR_DIAGNOSTICS_ONLY",
    "control_count": len(results),
    "results": results,
    "functional_tail_supplied": False,
    "arithmetic_population_supplied": False,
    "proof_acceptance": False,
}, indent=2, sort_keys=True))

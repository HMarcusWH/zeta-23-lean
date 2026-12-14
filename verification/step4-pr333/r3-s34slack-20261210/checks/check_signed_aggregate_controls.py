#!/usr/bin/env python3
"""Exact scalar boundary diagnostics; not Lean or arithmetic Data proofs."""
from fractions import Fraction as F
import json

results = []
def check(name, condition, scope):
    if not condition:
        raise RuntimeError(f"control failed: {name}")
    results.append({"name": name, "status": "PASS", "scope": scope})

def overhead(d, n, k, L, H, C=0):
    return (2*d+n)*L+C-k*H

def lower(n, L):
    return -F(7,3)*n*L

scope = "exact rational scalar diagnostic; no arithmetic datum instantiated"
check("served_constant", 18480*535919 == 9903783120, "integer identity")
check("signed_density_constant", 4*18480*535919 == 39615132480, "integer identity")

# Negative overhead is genuinely possible under the scalar source bounds.
d,n,k,b,L,H = F(4),F(3),F(1),F(4),F(4),F(64)
T = overhead(d,n,k,L,H)
check("negative_overhead_allowed", T < 0 and T >= lower(n,L), scope)

# The actual b>=1000 scale still does not imply nonnegative overhead.
d,n,k,b,L,H = F(1000000),F(999996),F(4),F(1000),F(1000),F(1000)**3
T = overhead(d,n,k,L,H)
check("large_b_negative_overhead_allowed", T < 0 and T >= lower(n,L), scope)
check("near_spanning_required", overhead(d,F(1),d-1,L,H) < lower(F(1),L),
      "counterexample after deleting near-spanning; not a kernel negative control")
check("height_bound_required", overhead(d,n,k,L,10*H) < lower(n,L),
      "counterexample after deleting the main-height bound")
check("completion_dimension_required", overhead(d,n,F(10),L,H) < lower(n,L),
      "counterexample after deleting n+k=d while retaining selected n")
check("nonnegative_completion_cost_required", overhead(d,n,k,L,H,-10**15) < lower(n,L),
      "counterexample when m49Q+k*m49G is replaced by arbitrary signed costs")
check("zero_prefix_boundary", overhead(F(0),F(0),F(0),L,H) == lower(F(0),L), scope)

# Independent positive-term certificate for the overhead estimate.
certificate_count = 0
for b in (F(4),F(1000)):
    for d in (F(0),F(4),F(1000000)):
        for fraction in (F(0),F(1,2),F(1)):
            k = fraction*4*d/(b*b)
            n = d-k
            for L in (b,2*b):
                for H in (-b**3,F(0),b**3):
                    for C in (F(0),d*L):
                        T = overhead(d,n,k,L,H,C)
                        certificate = C+(4*d*L-k*H)+F(8,3)*(n-F(3,4)*d)*L+F(2,3)*n*L
                        if certificate != T+F(7,3)*n*L or certificate < 0:
                            raise RuntimeError("positive-term certificate failed")
                        certificate_count += 1
check("positive_term_certificate", certificate_count == 216, scope)

ell,B = F(64),F(125,8)
L=ell*B
check("compensation_absorbed_at_literal_scale", F(7,3)*L <= ell**2*B, scope)
check("S_lower_bound_required", F(7,3)*L > ell**2*B*F(1,100),
      "boundary showing the S>=1 absorption hypothesis cannot be discarded")

# The displayed -2n log(d) gain is negligible at the served exponent bound.
# Use E>ell^40 B=ell^39 L, L>=b>=1000, and ell>=64; no B>=1 premise.
# log(d)<d and log(p)>=1 are paper inequalities, not floating-point tests.
check("sharp_gain_integer_majorant", 64**3*1000 > 2*9239, "integer majorant for the paper logarithm argument")
check("delta_is_not_J", 2*F(1000)-F(2000) < F(1000),
      "charge identification required when a covolume gain is subtracted")

eps,sigma,eta = F(1,1000),F(1,10),F(1,4)
check("strict_exponent_gap", 0<eps<F(1,100) and sigma>=0 and 6*eps+sigma<eta<=F(1,2)
      and 5*eps+sigma-F(1,2)<-eps, "exact rational exponent check")
check("full_row_positive_required", F(0) <= F(39615132480)*F(0),
      "n=0 cannot yield the eventual strict full-row contradiction")

print(json.dumps({"status":"PASS", "count":len(results),
    "certificate_tuples":certificate_count,
    "authority":"FINITE_DIAGNOSTICS_ONLY", "proof_acceptance":False,
    "independent_supplier_admitted":False,"results":results},indent=2,sort_keys=True))

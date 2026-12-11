"""Finite inference controls only; these do not evaluate actual L-function zeros."""
from fractions import Fraction as Q
from math import gcd
import json

def require(name, value):
    if not value:
        raise RuntimeError(name)
    results.append(name)

results = []
phi = sum(gcd(n, 18480) == 1 for n in range(1, 18481))
theta = Q(7, 8)
require('exact_totient_18480', phi == 3840)
require('exact_real_boundary_denominator', phi * theta * (1-theta) == 420)
require('nonzero_unit_imbalance_fits_strict_signed_budget', Q(1, 420) < 1)
require('coincident_orders_group_before_norm', abs(Q(1000-1000, 420)) == 0)
require('raw_occurrence_mass_is_not_equivalent', Q(1000+1000, 420) > 1)
require('negative_real_residue_does_not_obey_absolute_one_sided_bound', Q(-840, 420) <= 1 and abs(Q(-840, 420)) > 1)
require('unit_boundary_plus_positive_remainder_fails', Q(1) + Q(1, 1000000) > 1)
for imbalance in [0, 1, 2, 100, 419]:
    mass = Q(imbalance, 420)
    margin = (1-mass)/2
    require(f'strict_margin_{imbalance}', margin > 0 and mass+margin == (1+mass)/2 and mass+margin < 1)
# rho*(1-rho) = theta*(1-theta)+tau^2 + i*tau*(1-2theta).
for tau in [Q(1, 2), Q(1), Q(10), Q(100)]:
    a = theta*(1-theta) + tau*tau
    b = tau*(1-2*theta)
    denom2 = phi*phi*(a*a+b*b)
    residue_norm2 = 1/denom2
    require(f'positive_frequency_norm_{tau}', residue_norm2 > 0)
    require(f'saturated_real_budget_forbids_nonzero_frequency_{tau}', -residue_norm2 < 0)
print(json.dumps({'status':'PASS_FINITE_INFERENCE_CONTROLS_ONLY','count':len(results),'checks':results,'actual_zero_evaluations':0,'proof_acceptance':False},indent=2))

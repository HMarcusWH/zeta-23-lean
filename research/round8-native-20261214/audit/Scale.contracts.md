# Printed theta-prime-band scale support: frozen statement design

Status: expected statements frozen before implementation, not compiler evidence.
Namespace: `Zeta23.Step4Compression.Native.ThetaPrimeBands`.
Source: supplied native specification Part 1 D1--D2 and original Bridge Sections 2--5.
Preserve `scaleKappa delta = delta / 1000` throughout.

Definitions over the real numbers:

```
admissibleDelta delta := 0 < delta and delta < 1 / 1000
scaleA delta := 1 / 2 - delta
scaleKappa delta := delta / 1000
deltaForRightZero beta := min (1 / 2000) ((beta - 1 / 2) / 8)
fixedZeroMargin beta delta := beta - 1 / 2 - delta - scaleA delta * scaleKappa delta
primeHorizon delta m := m ^ (1 / scaleA delta)
excessMargin delta m := m ^ (-1 + scaleKappa delta)
lowerPrimeWindow delta m := primeHorizon delta m * m ^ (-2 * scaleKappa delta)
```

Exact requested theorem statements (Lean notation, declarations only):

```lean
delta_for_right_zero_valid (beta : Real) (hbeta : 1 / 2 < beta) :
  admissibleDelta (deltaForRightZero beta) and
    4 * deltaForRightZero beta < beta - 1 / 2

scale_parameter_bounds (delta : Real) (hdelta : admissibleDelta delta) :
  0 < scaleA delta and scaleA delta < 1 / 2 and
    0 < scaleKappa delta and scaleKappa delta < 1 / 1000000

fixed_zero_margin_pos (beta delta : Real) (hdelta : admissibleDelta delta)
    (hfit : 4 * delta < beta - 1 / 2) :
  0 < fixedZeroMargin beta delta

sensor_cost_exponent_lt_one (delta : Real) (hdelta : admissibleDelta delta) :
  (2 + 60 * scaleKappa delta) * scaleA delta < 1

prime_horizon_pow_scaleA (delta m : Real) (hdelta : admissibleDelta delta)
    (hm : 0 < m) :
  primeHorizon delta m ^ scaleA delta = m

prime_power_margin_ratio (delta m : Real) (hdelta : admissibleDelta delta)
    (hm : 0 < m) :
  lowerPrimeWindow delta m ^ (-(1 : Real) / 2) / excessMargin delta m =
    primeHorizon delta m ^ (-delta)

hoeffding_margin_identity (delta m : Real) (hdelta : admissibleDelta delta)
    (hm : 0 < m) :
  excessMargin delta m ^ (2 : Nat) * lowerPrimeWindow delta m =
    primeHorizon delta m ^ (2 * delta)

fixed_zero_margin_ratio (beta delta m : Real) (hdelta : admissibleDelta delta)
    (hm : 0 < m) :
  primeHorizon delta m ^ (-(1 - beta)) / excessMargin delta m =
    primeHorizon delta m ^ fixedZeroMargin beta delta
```

Here `and` in this human-readable contract denotes Lean conjunction `∧`.
All powers with real exponents are real powers; the explicit natural exponent 2
in the Hoeffding identity is the ordinary square.

Scope boundary: these declarations establish the printed scale arithmetic and
the existence of a positive numerical separation exponent for an arbitrary real
beta greater than one half. They do not construct regular bands, prove an
explicit formula, exhibit an actual off-critical zero, or establish prime excess.
Neither P00 nor P10 is completed by this support module.

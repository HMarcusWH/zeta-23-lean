# Native energy continuation contract

This continuation uses the unchanged `residual` from `ExactPrefixEnergy.Residual` and the explicit common period `(2 * J)!`. The period integral is with respect to real Lebesgue measure. Its endpoints are `0` and the real cast of that actual period.

The complete energy is indexed by `n : Nat` with physical cell index `k = n + 1`; its summand is exactly `residual J o e (n + 1)^2 / ((n + 1) * (n + 2))`. There is no cutoff and no default-value use of a nonsummable `tsum`. Signed cross terms use the same physical cell index and kernel, and their absolute summability is proved.

The integral identity targets the Bochner integral over `Set.Ioi (1 : Real)` of `residual J o e x ^ 2 / x ^ 2`, against `volume`. Integrability is established before using the integral. The harmless single point at 1 does not alter this integral. Each physical half-open cell `[k,k+1)` uses the existing real-floor unit-cell theorem; the exact cell weight is `1 / (k * (k + 1))`.

Theorems may state the existing source hypotheses `0 < J` and `Even J`, which include every intended positive dyadic scale. The positive-index convention excludes the singular cell at zero explicitly.

The Mellin target, when its analytic suppliers have been built, is the actual full integral over `[1,infinity)` of the residual against the complex power `x^(-s-1)`, and its exact equality to `(1 - riemannZeta s * W J o e s) / s` on `0 < s.re`, away from 1. Its endpoint requires a proved removable product, with value `W'(1)`. A conditional transform receiver does not close this package. The actual-zero energy bound likewise depends on that proved Mellin identity, not a supplied vanishing or transform equation.

Status: implementation in progress; this contract is not a proof receipt or a work-package closure claim.

## Mellin expected public declarations

The definitions use complex powers of the positive physical denominators:

```lean
def sourceDirichlet (J : ℕ) (o e : ℝ) (s : ℂ) : ℂ :=
  ∑ d ∈ sourceSupport J, (repairedWeight J o e d : ℂ) * (d : ℂ) ^ (-s)

def residualMellin (J : ℕ) (o e : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 1, (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1)

theorem residual_mellin_integrable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (residual J o e x : ℂ) *
      (x : ℂ) ^ (-s - 1)) (Set.Ioi 1)

theorem residual_mellin_eq (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (s : ℂ)
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    residualMellin J o e s =
      (1 - riemannZeta s * sourceDirichlet J o e s) / s

theorem zeta_sourceDirichlet_removable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Tendsto (fun s : ℂ => riemannZeta s * sourceDirichlet J o e s)
      (𝓝[≠] 1) (𝓝 (deriv (sourceDirichlet J o e) 1))
```

The analytic supplier is a native extraction of the first-order section of `Zeta23/OPICAFollowup/ProfileEulerMaclaurin.lean`, from sealed commit `96555f1f47974e1844dbc74b44d289c1f386f297`, blob `3de2243c14159d56ad109b644bcdd487073cb4a7`. It has only Mathlib mathematical dependencies. The source transform will follow by actual positive-denominator rescaling of the fractional-part integral and the already-proved reciprocal balance. No assumption of the target transform will be introduced.

## Actual-zero detector expected declaration

```lean
theorem energy_lower_at_actual_right_zero (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (ρ : ℂ)
    (hzero : riemannZeta ρ = 0) (hhalf : 1 / 2 < ρ.re) (hone : ρ.re < 1) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 *
      ((J : ℝ) + 1) ^ (2 * ρ.re - 1) ≤ energy J o e
```

The zero carrier is Mathlib's actual complex zeta function with its literal zero equation. The constant uses the square of the complex norm, and the length is exactly `J + 1`. The proof must use the proved source transform and the actual prefix cancellation before weighted Cauchy–Schwarz. This signature has no transform or lower-bound hypothesis.

## Explicit real-cast clarification

During actual pinned compilation, Lean's polymorphic elaboration required an explicit inner field type for the finite source coefficient. The `sourceDirichlet` coefficient in the displayed expected declaration above is the literal real repaired coefficient, cast as `((repairedWeight J o e d : ℝ) : ℂ)`. It must not be elaborated as `repairedWeight J (o : ℂ) (e : ℂ) d`. The implementation and independent expected consumer both use the explicit inner `ℝ` cast. Fractional parts likewise have real inner type before their outer complex cast. This clarifies the originally frozen real-source contract; it does not change its mathematical source.

## Full Plancherel expected declaration

```lean
theorem energy_eq_mellin_plancherel (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e = 1 / (2 * Real.pi) * ∫ t : ℝ,
      ‖1 - riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        sourceDirichlet J o e ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
        ((1 / 4 : ℝ) + t ^ 2)
```

The associated integrability theorem must cover the entire real frequency axis. The actual log-residual is `exp(-u/2) * R(exp u)` for `u > 0`, and zero otherwise; its value at the single endpoint 0 is immaterial. Both L1 and L2 membership must be proved. The Fourier supplier is a native extraction from `LogFourierSobolev.lean` at the sealed commit, blob `2a111657aa7fbddea13a83c2a8d811884a389bac`, with the exact no-2*pi phase and the factor `1/(2*pi)` explicitly retained.

## Elementary upper estimate expected declarations

`EnergyUpper.lean` supplies the exact remaining inverse-square mass and actual coefficient-cap consequence:

```lean
theorem energy_le_residualBound_sq_div_prefix (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e ≤ residualBound J o e ^ 2 / ((J : ℝ) + 1)

theorem energy_le_linear_coefficientCap (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e ≤ (2 * coefficientCap o e + 1) ^ 2 * (J : ℝ)
```

These are upper-estimate suppliers for the elementary endpoint branch. They do not prove the full A12 exact exponent, which still requires the A09/A10/A11 uniform upper estimates, the critical-line zeta growth estimate, and the actual-zero supremum and logarithmic-limit assembly. The resulting exact characterization in terms of the unknown zero displacement is independent of the theta-to-prime and tensor routes. Those routes serve the separate zero-exclusion goal and the later specialization of the energy rate to zero.

## Complex Dirichlet parity expected declarations

`DirichletParity.lean` defines `moebiusDirichlet`, `oddMoebiusDirichlet`, and `evenMoebiusDirichlet` using the exact finite positive-index sums of `(moebius d : Complex) * (d : Complex)^(-s)`. The odd/even versions filter the same `Finset.Ioc 0 N`. All vanish at `N = 0`.

The roots, for every `N : Nat` and `s : Complex`, are:

```lean
theorem evenMoebiusDirichlet_eq_halved (N : ℕ) (s : ℂ) :
  evenMoebiusDirichlet N s = -((2 : ℂ) ^ (-s)) * oddMoebiusDirichlet (N / 2) s

theorem moebiusDirichlet_eq_odd_sub_halved (N : ℕ) (s : ℂ) :
  moebiusDirichlet N s = oddMoebiusDirichlet N s -
    (2 : ℂ) ^ (-s) * oddMoebiusDirichlet (N / 2) s

theorem oddMoebiusDirichlet_eq_finite_halving_sum (N : ℕ) (s : ℂ) :
  oddMoebiusDirichlet N s = ∑ j ∈ Finset.range N,
    (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s
```

The finite identity retains natural division at every halving. The cutoff `range N` is valid for all N, including zero, because `N < 2^N`. Terms beyond this cutoff vanish, so the complete indexed version is a finite-support `tsum`, not an analytic convergence assumption.

## Frozen implementation status

All nine owned native modules compiled freshly under the unchanged pinned host Lean/Mathlib configuration before this source freeze. Earlier in-progress markers describe contract-freeze history. Independent expected consumers, axiom checks, semantic negatives, and package closure are determined by the separately recorded root/runtime receipts. No A09/A10/A11/full-A12 closure is claimed.

## Explicit finite-support convergence root

The final frozen Dirichlet interface also exposes the complete-sum supplier directly:

```lean
theorem dirichlet_halving_term_eq_zero (N j : ℕ) (s : ℂ) (hj : N ≤ j) :
  (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s = 0

theorem dirichlet_halving_summable (N : ℕ) (s : ℂ) :
  Summable (fun j : ℕ =>
    (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s)

theorem oddMoebiusDirichlet_eq_complete_halving_sum (N : ℕ) (s : ℂ) :
  oddMoebiusDirichlet N s = ∑' j : ℕ,
    (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s
```

These statements have no positivity assumption on N and no half-plane assumption on s. Their proof uses the actual zero tails, and the final module including the explicit summability root compiled freshly before the hash freeze.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Printed theta-prime-band scale arithmetic

The definitions here preserve the parameters of the archived theta bridge:
`a = 1/2 - δ`, `κ = δ/1000`, `X = m^(1/a)`, and `η = m^(-1+κ)`.
The positive real scale `m` may subsequently be instantiated with `q^u`.

The results prove parameter selection and exact power identities used in the
prime-power error, concentration estimate, and fixed-zero separation argument.
They do not construct regular bands or a prime-excess witness. In particular,
this is numerical support for P00/P04/P06, not completion of P00 or P10.
No zeta-zero, tensor-comparison, or Riemann-hypothesis premise is imported.

Source: `Zeta23-Native-Proof-and-Build-2026-12-14.md`, Part 1 D1--D2;
the archived `Bridge.md`, Sections 2--5. This reconstruction retains the printed
parameters, which differ from those in the upstream Lean implementation.
-/

noncomputable section

namespace Zeta23.Step4Compression.Native.ThetaPrimeBands

/-- The strict small-parameter range used by the printed bridge. -/
def admissibleDelta (δ : ℝ) : Prop := 0 < δ ∧ δ < 1 / 1000

/-- Exponent relating the multiplicity scale to the prime horizon. -/
def scaleA (δ : ℝ) : ℝ := 1 / 2 - δ

/-- The printed regularity/excess parameter; do not substitute `1/J`. -/
def scaleKappa (δ : ℝ) : ℝ := δ / 1000

/-- A fixed positive parameter chosen from a hypothetical right zero's real part. -/
def deltaForRightZero (β : ℝ) : ℝ := min (1 / 2000) ((β - 1 / 2) / 8)

/-- Exponent separating a fixed-zero witness from the requested excess margin. -/
def fixedZeroMargin (β δ : ℝ) : ℝ :=
  β - 1 / 2 - δ - scaleA δ * scaleKappa δ

/-- Prime horizon at a positive multiplicity scale. -/
def primeHorizon (δ m : ℝ) : ℝ := m ^ (1 / scaleA δ)

/-- Required prime-excess margin. -/
def excessMargin (δ m : ℝ) : ℝ := m ^ (-1 + scaleKappa δ)

/-- Lower endpoint of the prime window used in the discarded-prime-power error. -/
def lowerPrimeWindow (δ m : ℝ) : ℝ :=
  primeHorizon δ m * m ^ (-2 * scaleKappa δ)

/-- The parameter is chosen before the scale, with a strict displacement margin. -/
theorem delta_for_right_zero_valid (β : ℝ) (hβ : 1 / 2 < β) :
    admissibleDelta (deltaForRightZero β) ∧
      4 * deltaForRightZero β < β - 1 / 2 := by
  have hpos : 0 < deltaForRightZero β := by
    unfold deltaForRightZero
    exact lt_min (by norm_num) (by linarith)
  have hsmall : deltaForRightZero β ≤ 1 / 2000 :=
    min_le_left _ _
  have hfit : deltaForRightZero β ≤ (β - 1 / 2) / 8 :=
    min_le_right _ _
  refine ⟨⟨hpos, ?_⟩, ?_⟩ <;> linarith

/-- All strict positivity and smallness conditions for the two printed exponents. -/
theorem scale_parameter_bounds (δ : ℝ) (hδ : admissibleDelta δ) :
    0 < scaleA δ ∧ scaleA δ < 1 / 2 ∧
      0 < scaleKappa δ ∧ scaleKappa δ < 1 / 1000000 := by
  rcases hδ with ⟨hpos, hsmall⟩
  dsimp [scaleA, scaleKappa]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A fixed right-zero displacement supplies a strictly positive exponent gap. -/
theorem fixed_zero_margin_pos (β δ : ℝ) (hδ : admissibleDelta δ)
    (hfit : 4 * δ < β - 1 / 2) :
    0 < fixedZeroMargin β δ := by
  have hpos := hδ.1
  dsimp [fixedZeroMargin, scaleA, scaleKappa]
  nlinarith only [hpos, hfit, sq_nonneg δ]

/-- The printed low-sensor exponent remains strictly below the prime-scale exponent. -/
theorem sensor_cost_exponent_lt_one (δ : ℝ) (hδ : admissibleDelta δ) :
    (2 + 60 * scaleKappa δ) * scaleA δ < 1 := by
  have hpos := hδ.1
  dsimp [scaleA, scaleKappa]
  nlinarith only [hpos, sq_nonneg δ]

/-- The real-power horizon recovers the original multiplicity scale exactly. -/
theorem prime_horizon_pow_scaleA (δ m : ℝ) (hδ : admissibleDelta δ)
    (hm : 0 < m) :
    primeHorizon δ m ^ scaleA δ = m := by
  have ha : scaleA δ ≠ 0 := (scale_parameter_bounds δ hδ).1.ne'
  have hcancel : (1 / scaleA δ) * scaleA δ = (1 : ℝ) := by
    field_simp [ha]
  rw [primeHorizon, ← Real.rpow_mul hm.le, hcancel, Real.rpow_one]

private theorem horizon_pos (δ m : ℝ) (hm : 0 < m) :
    0 < primeHorizon δ m :=
  Real.rpow_pos_of_pos hm _

private theorem excessMargin_eq_horizon (δ m : ℝ) (hδ : admissibleDelta δ)
    (hm : 0 < m) :
    excessMargin δ m = primeHorizon δ m ^
      (scaleA δ * (-1 + scaleKappa δ)) := by
  calc
    excessMargin δ m =
        (primeHorizon δ m ^ scaleA δ) ^ (-1 + scaleKappa δ) := by
      rw [prime_horizon_pow_scaleA δ m hδ hm]
      rfl
    _ = _ := (Real.rpow_mul (horizon_pos δ m hm).le _ _).symm

private theorem lowerPrimeWindow_eq_horizon (δ m : ℝ) (hδ : admissibleDelta δ)
    (hm : 0 < m) :
    lowerPrimeWindow δ m =
      primeHorizon δ m ^ (1 - 2 * scaleA δ * scaleKappa δ) := by
  have hX := horizon_pos δ m hm
  calc
    lowerPrimeWindow δ m = primeHorizon δ m *
        (primeHorizon δ m ^ scaleA δ) ^ (-2 * scaleKappa δ) := by
      rw [prime_horizon_pow_scaleA δ m hδ hm]
      rfl
    _ = primeHorizon δ m ^ (1 : ℝ) *
        primeHorizon δ m ^ (scaleA δ * (-2 * scaleKappa δ)) := by
      rw [Real.rpow_one, Real.rpow_mul hX.le]
    _ = primeHorizon δ m ^ (1 + scaleA δ * (-2 * scaleKappa δ)) :=
      (Real.rpow_add hX _ _).symm
    _ = _ := by
      congr 1
      ring

/-- Exact relative exponent of the prime-power error: `Y^(-1/2)/η = X^(-δ)`. -/
theorem prime_power_margin_ratio (δ m : ℝ) (hδ : admissibleDelta δ)
    (hm : 0 < m) :
    lowerPrimeWindow δ m ^ (-(1 : ℝ) / 2) / excessMargin δ m =
      primeHorizon δ m ^ (-δ) := by
  have hX := horizon_pos δ m hm
  rw [lowerPrimeWindow_eq_horizon δ m hδ hm, excessMargin_eq_horizon δ m hδ hm,
    ← Real.rpow_mul hX.le, ← Real.rpow_sub hX]
  congr 1
  dsimp [scaleA, scaleKappa]
  ring

/-- Exact concentration exponent: `η²Y = X^(2δ)` at every positive scale. -/
theorem hoeffding_margin_identity (δ m : ℝ) (hδ : admissibleDelta δ)
    (hm : 0 < m) :
    excessMargin δ m ^ (2 : ℕ) * lowerPrimeWindow δ m =
      primeHorizon δ m ^ (2 * δ) := by
  have hX := horizon_pos δ m hm
  rw [excessMargin_eq_horizon δ m hδ hm, lowerPrimeWindow_eq_horizon δ m hδ hm,
    ← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
  congr 1
  dsimp [scaleA, scaleKappa]
  ring

/-- Exact growth ratio of the fixed-zero amplitude to the required margin. -/
theorem fixed_zero_margin_ratio (β δ m : ℝ) (hδ : admissibleDelta δ)
    (hm : 0 < m) :
    primeHorizon δ m ^ (-(1 - β)) / excessMargin δ m =
      primeHorizon δ m ^ fixedZeroMargin β δ := by
  have hX := horizon_pos δ m hm
  rw [excessMargin_eq_horizon δ m hδ hm, ← Real.rpow_sub hX]
  congr 1
  dsimp [fixedZeroMargin, scaleA, scaleKappa]
  ring

end Zeta23.Step4Compression.Native.ThetaPrimeBands

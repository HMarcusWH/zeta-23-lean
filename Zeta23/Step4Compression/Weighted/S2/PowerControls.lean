import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Generic mathematical counterchecks for two invalid S2 inferences.
These are statements about real powers and quantifiers, not counterexamples
to the actual arithmetic estimate or to the Riemann hypothesis.
-/

namespace Zeta23.Step4Compression.Weighted.S2
open Filter

/-- At an unchanged exponent, coefficient-one normalization holds eventually
exactly when the original coefficient is already at most one. -/
theorem eventual_power_coefficient_one_iff (C a : ℝ) :
    (∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ a) ↔ C ≤ 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, hx0⟩ := (h.and (eventually_gt_atTop (0 : ℝ))).exists
    have hpos : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
    have hmul : C * x ^ a ≤ 1 * x ^ a := by simpa only [one_mul] using hx
    exact le_of_mul_le_mul_right hmul hpos
  · intro h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hx a).le

/-- A witness at each horizon does not give one witness valid eventually.
The parameter here is a real number; no actual prime-error model is asserted. -/
theorem moving_horizon_parameter_does_not_fix :
    (∀ x : ℝ, ∃ d : ℝ, x ≤ d) ∧
      ¬ (∃ d : ℝ, ∀ᶠ x : ℝ in atTop, x ≤ d) := by
  constructor
  · exact fun x => ⟨x, le_rfl⟩
  · rintro ⟨d, h⟩
    obtain ⟨x, hx, hxd⟩ := (h.and (eventually_gt_atTop d)).exists
    exact (not_lt_of_ge hx) hxd

end Zeta23.Step4Compression.Weighted.S2

import Zeta23.Step4Compression.Native.S5Prefix.Targets

namespace Zeta23.Step4Compression.Native.S5Prefix

open Zeta23.Step4Compression.Native.S5 Zeta23.OPICATerminal

/-- The orderwise lower estimate needed to obstruct quadratic contraction.
The asymptotic estimate for `prefixQuad` is a separate analytic obligation. -/
def eventualQuadPrefixRateLower (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ X ≥ B, admissibleX X →
    standardAlpha j / 2 + (1 - standardAlpha j) * displacement - ε ≤
      Real.log (1 + prefixQuad (standardAlpha j) X) / (2 * Real.log X)

/-- An eventual lower estimate for the actual quadratic prefix energy
contradicts the fixed-order cofinal contraction at any `θ < 1`. The same
admissible horizon supplies the lower and upper estimates. -/
theorem not_quad_contraction_of_eventual_lower {j : ℕ} {θ : ℝ}
    (hj : 1 ≤ j) (hθ : θ < 1) (hl : eventualQuadPrefixRateLower j) :
    ¬ quadContraction j θ := by
  intro hu
  have hα : 0 < standardAlpha j := by
    have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hj)
    unfold standardAlpha
    positivity
  let rate := standardAlpha j / 2 + (1 - standardAlpha j) * displacement
  have hgap : θ * displacement < rate := by
    dsimp [rate]
    rcases displacement_nonneg.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simpa using half_pos hα
    · have hlt := mul_lt_mul_of_pos_right hθ hpos
      have hcost := mul_nonneg hα.le (sub_nonneg.mpr displacement_le_half)
      nlinarith only [hlt, hcost]
  let ε := (rate - θ * displacement) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  obtain ⟨B, hB⟩ := hl ε hε
  obtain ⟨X, hXB, hX, hUpper⟩ := hu ε hε B
  have hLower := hB X hXB hX
  change rate - ε ≤ _ at hLower
  dsimp only [ε] at hLower hUpper
  linarith only [hgap, hLower, hUpper]

/-- The orderwise estimates rule out the existential quadratic supplier. -/
theorem not_independent_signed_prefix_supplier_target_of_eventual_lower
    (hl : ∀ j : ℕ, 1 ≤ j → eventualQuadPrefixRateLower j) :
    ¬ independent_signed_prefix_supplier_target := by
  rintro ⟨j, hj, θ, _, hθ, hu⟩
  exact not_quad_contraction_of_eventual_lower hj hθ (hl j hj) hu

end Zeta23.Step4Compression.Native.S5Prefix

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A one-sided lower tail controls every original second scale.

This narrow analytic module uses no project supplier, arithmetic construction,
selector, or candidate-local copy of the balanced target. The original scale
factor is exactly 10^6. The same D is fixed before the first scale and every u.
The independent literal fixture was frozen before this candidate. -/
noncomputable section
open Real Filter
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- The lower tail alone controls all u above the original left endpoint.
Equality in the exponent margin is permitted because D remains explicit. -/
theorem eventual_second_scale_lower_of_power (R : ℝ → ℝ) (α s D : ℝ)
    (hα : 0 ≤ α) (hmargin : 1 / 2 - s ≤ (10 ^ 6 : ℝ) * α)
    (hD : 0 ≤ D)
    (tail : ∀ᶠ y : ℝ in atTop, -R y ≤ D * y ^ (-α)) :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
      -R (Real.exp u) ≤ D * x ^ (-1 / 2 + s) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (tendsto_exp_atTop.eventually tail)
  have grow : Tendsto (fun x : ℝ => (10 ^ 6 : ℝ) * Real.log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [grow.eventually_ge_atTop U, eventually_ge_atTop (2 : ℝ)]
    with x hthreshold hx2
  intro u hu
  have hb := hU u (hthreshold.trans hu)
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith : 1 ≤ x)
  have hpow : (Real.exp u) ^ (-α) ≤ x ^ (-1 / 2 + s) := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    have hscaled := mul_le_mul_of_nonneg_right hu hα
    have hmarginlog := mul_le_mul_of_nonneg_right hmargin hlog
    nlinarith only [hscaled, hmarginlog]
  exact hb.trans (mul_le_mul_of_nonneg_left hpow hD)

/-- One-sided decay with exponent 1/(2*10^6) suffices for every positive
requested tolerance. This controls the zero-coefficient second-scale error;
it is not a necessity statement for arbitrary balanced coefficients. -/
theorem eventual_second_scale_lower_critical (R : ℝ → ℝ) (s D : ℝ)
    (hs : 0 < s) (hD : 0 ≤ D)
    (tail : ∀ᶠ y : ℝ in atTop,
      -R y ≤ D * y ^ (-(1 / 2000000 : ℝ))) :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
      -R (Real.exp u) ≤ D * x ^ (-1 / 2 + s) := by
  apply eventual_second_scale_lower_of_power R (1 / 2000000) s D
    (by norm_num) _ hD tail
  norm_num <;> linarith

end Zeta23Arithmetic.Research.Step4Compression.S34Slack

import Zeta23.RHReference.DirectWindowContract
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Complete windows from an eventual literal-source estimate

The amplitude is fixed before the eventual threshold is chosen. A strictly
larger exponent absorbs it, and a complete real window is then selected beyond
that threshold. No zero-exclusion theorem or arithmetic supplier is used here.
-/

set_option autoImplicit false

noncomputable section

open Filter
open Zeta23.OPICARound6.PrimeDeficit

namespace Zeta23.RHReference

/-- A fixed amplitude is absorbed by any strictly positive exponent gap.
The amplitude need not be positive. -/
theorem eventual_literal_upper_one_of_eventual_upper {u t A : ℝ}
    (hut : u < t)
    (hupper : ∀ᶠ x : ℝ in atTop, literalG x ≤ A * x ^ (1 / 2 + u)) :
    ∀ᶠ x : ℝ in atTop, literalG x ≤ x ^ (1 / 2 + t) := by
  filter_upwards [hupper,
    (tendsto_rpow_atTop (sub_pos.mpr hut)).eventually_ge_atTop A,
    eventually_gt_atTop (0 : ℝ)] with x hx hA hxpos
  calc
    literalG x ≤ A * x ^ (1 / 2 + u) := hx
    _ ≤ x ^ (t - u) * x ^ (1 / 2 + u) :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hxpos.le _)
    _ = x ^ (1 / 2 + t) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring

/-- One eventual estimate controls every real point of arbitrarily late
complete native windows. -/
theorem cofinal_literal_windows_of_eventual_upper_one {t : ℝ}
    (hupper : ∀ᶠ x : ℝ in atTop, literalG x ≤ x ^ (1 / 2 + t)) :
    CofinalLiteralWindowUpper t 1 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp hupper
  intro B
  refine ⟨max (max B 2) X, le_max_left _ _, ?_⟩
  intro x hx
  simpa only [one_mul] using hX x ((le_max_right _ _).trans hx.1)

end Zeta23.RHReference

#print axioms Zeta23.RHReference.eventual_literal_upper_one_of_eventual_upper
#print axioms Zeta23.RHReference.cofinal_literal_windows_of_eventual_upper_one

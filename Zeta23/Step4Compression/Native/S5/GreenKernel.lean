import Zeta23.Step4Compression.Common.Definitions

/-! Initial first-order Green support. The right-jet and higher Volterra
identities are separate pending contracts. -/
namespace Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Common

theorem causal_green_one_eq_max (s : ℝ) :
    causalGreenOne s = max (Real.exp (s / 2) - Real.exp (-s / 2)) 0 := by
  by_cases hs : 0 ≤ s
  · rw [causalGreenOne, if_pos hs, max_eq_left]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  · rw [causalGreenOne, if_neg hs, max_eq_right]
    exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))

theorem causal_green_one_continuous : Continuous causalGreenOne := by
  have h : causalGreenOne = fun s => max (Real.exp (s / 2) - Real.exp (-s / 2)) 0 :=
    funext causal_green_one_eq_max
  rw [h]
  fun_prop

theorem causal_green_one_nonneg (s : ℝ) : 0 ≤ causalGreenOne s := by
  rw [causal_green_one_eq_max]
  exact le_max_right _ _

theorem causal_green_one_mono : Monotone causalGreenOne := by
  intro s t hst
  rw [causal_green_one_eq_max, causal_green_one_eq_max]
  have h₁ := Real.exp_le_exp.mpr (show s / 2 ≤ t / 2 by linarith)
  have h₂ := Real.exp_le_exp.mpr (show -t / 2 ≤ -s / 2 by linarith)
  exact max_le_max (sub_le_sub h₁ h₂) le_rfl

theorem causal_green_one_at_zero : causalGreenOne 0 = 0 := by simp [causalGreenOne]

theorem causal_green_one_le_exp {s : ℝ} (hs : 0 ≤ s) :
    causalGreenOne s ≤ Real.exp (s / 2) := by
  simp only [causalGreenOne, if_pos hs]
  linarith [Real.exp_pos (-s / 2)]

end Zeta23.Step4Compression.Native.S5

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small Mathlib-only receiving slice. Independent of arithmetic sources.
Candidate source, not a compiler receipt. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Fixed tolerance and fixed positive coefficient growth: an admissible
ε exists with both exponent margins. -/
theorem m50_choose_epsilon (η α : ℝ) (hη : 0<η) (hα : 0<α) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/100 ∧ 6*ε<η ∧ ε≤1e6*α := by
  let ε : ℝ := min (min (η/12) (1/200)) (1e6*α)
  have he : 0<ε := by dsimp [ε]; positivity
  have ha : ε≤min (η/12) (1/200) := min_le_left _ _
  refine ⟨ε,he,?_,?_,min_le_right _ _⟩
  · linarith [ha.trans (min_le_right (η/12) (1/200:ℝ))]
  · linarith [ha.trans (min_le_left (η/12) (1/200:ℝ))]

/-- Coefficient bound on the actual first-scale clock. -/
theorem m50_coefficient_envelope (x ε α : ℝ) (hx : 1≤x) (hεα : ε≤1e6*α) :
    x^ε≤Real.exp (α*(1e6*Real.log x)) := by
  rw [Real.rpow_def_of_pos (by linarith : 0<x)]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hεα (Real.log_nonneg hx)
  nlinarith only [hh]

/-- Weaker signed-selector tail is exactly the square-root scale. -/
theorem m50_square_root_tail (x : ℝ) (hx : 0<x) :
    Real.exp (-(1e6*Real.log x)/(2*1e6))=x^(-1/2:ℝ) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1 <;> ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation

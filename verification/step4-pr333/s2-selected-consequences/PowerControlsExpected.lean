import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Independent mathematical controls frozen before their proof bodies.
They concern real powers and quantifier order, not actual prime-error values.
-/
namespace Step4S2PowerControlsExpected
open Filter
noncomputable section

def CoefficientOne : Prop :=
  ∀ C a : ℝ, (∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ a) ↔ C ≤ 1

def MovingParameter : Prop :=
  (∀ x : ℝ, ∃ d : ℝ, x ≤ d) ∧
    ¬ (∃ d : ℝ, ∀ᶠ x : ℝ in atTop, x ≤ d)

end
end Step4S2PowerControlsExpected

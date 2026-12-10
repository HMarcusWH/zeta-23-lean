import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Independent literal expectations. Frozen before the follow-up candidate.
No candidate module or arithmetic supplier is imported. -/
noncomputable section
open Filter
namespace S34SlackR3FollowupExpected

def UniformLowerPower : Prop :=
  ∀ (R : ℝ → ℝ) (α s D : ℝ)
    (_hα : 0 ≤ α) (_hmargin : 1 / 2 - s ≤ (10 ^ 6 : ℝ) * α)
    (_hD : 0 ≤ D)
    (_tail : ∀ᶠ y : ℝ in atTop, -R y ≤ D * y ^ (-α)),
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
      -R (Real.exp u) ≤ D * x ^ (-1 / 2 + s)

def CriticalLowerPower : Prop :=
  ∀ (R : ℝ → ℝ) (s D : ℝ) (_hs : 0 < s) (_hD : 0 ≤ D)
    (_tail : ∀ᶠ y : ℝ in atTop,
      -R y ≤ D * y ^ (-(1 / 2000000 : ℝ))),
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
      -R (Real.exp u) ≤ D * x ^ (-1 / 2 + s)

end S34SlackR3FollowupExpected

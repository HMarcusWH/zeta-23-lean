import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! Independent finite-index count expectation. Written before the candidate. -/
noncomputable section
namespace S34SlackR3MeshExpected

def ClippedGridSize : Prop :=
  ∀ s Y : ℝ, 1 ≤ Y →
    (Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) : ℝ) + 1 <
      Y ^ (1 - s) + 2

end S34SlackR3MeshExpected

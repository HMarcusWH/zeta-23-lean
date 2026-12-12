import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Repeat-comparison expectations for the elementary logarithmic tail proof.
Written after the mathematical proof and scratch prototype, before promotion
to the canonical support module. This is NOT a prospectively independent
fixture and does not satisfy that qualification gate for an actual source root.
The original actual-tail fixtures remain separate and unchanged. -/

noncomputable section
open scoped BigOperators

namespace R3S2FollowupExpected

def LogTailStep : Prop :=
  ∀ {A x : ℝ}, 1 ≤ A → 5 ≤ x →
    Real.log (A * (x + 6)) / x ^ 2 ≤
      (Real.log (A * (x + 5)) + 1) / (x - 1) -
      (Real.log (A * (x + 6)) + 1) / x

def LogTailPartial : Prop :=
  ∀ {A : ℝ}, 1 ≤ A → ∀ (N k : ℕ), 5 ≤ N →
    ∑ i ∈ Finset.range k,
      Real.log (A * ((N + i : ℕ) + 6)) / ((N + i : ℕ) : ℝ) ^ 2 ≤
      (Real.log (A * ((N : ℝ) + 5)) + 1) / ((N : ℝ) - 1)

end R3S2FollowupExpected

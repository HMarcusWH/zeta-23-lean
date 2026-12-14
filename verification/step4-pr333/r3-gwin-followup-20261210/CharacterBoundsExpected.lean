module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Independent literal expectations for the R3 GWIN follow-up: quantitative
cancellation for actual nonprincipal Dirichlet characters. Authored before the
candidate proof. No project imports, candidate definitions, or analytic packet
premises are used. These are propositions, not proof claims. -/

public section
noncomputable section
open Finset

namespace R3GWINFollowupExpected

def characterPartialSumBound : Prop :=
  ∀ (q : ℕ), 0 < q →
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (N : ℕ),
        ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ (q : ℝ)

def characterLogTwistBound : Prop :=
  ∀ (q : ℕ), 0 < q →
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (t : ℝ),
          ‖∑ n ∈ Finset.Icc 1 N,
            χ (n : ZMod q) *
              Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))‖ ≤
            (q : ℝ) * (1 + |t| * Real.log (N : ℝ))

end R3GWINFollowupExpected

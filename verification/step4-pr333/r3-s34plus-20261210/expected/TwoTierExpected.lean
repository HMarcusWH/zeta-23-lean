import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Independent literal expectations frozen before the candidate proofs.
This file imports no R3 candidate. No arithmetic depth estimate is claimed. -/
noncomputable section
open scoped Classical BigOperators

namespace R3S34PlusExpected

def finite_two_tier_basis_expected {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (E F : Finset V) (hFE : F ⊆ E) : Prop :=
  ∃ B : Finset V, B ⊆ E ∧ LinearIndepOn ℂ id (B : Set V) ∧
    Submodule.span ℂ (B : Set V) = Submodule.span ℂ (E : Set V) ∧
    (B ∩ F).card = Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V))

def finite_two_tier_cost_expected {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (E F : Finset V) (hFE : F ⊆ E)
    (cost : V → ℝ) (τ H : ℝ)
    (hF : ∀ x ∈ F, cost x ≤ τ) (hE : ∀ x ∈ E, cost x ≤ H) : Prop :=
  ∃ B : Finset V, B ⊆ E ∧ LinearIndepOn ℂ id (B : Set V) ∧
    Submodule.span ℂ (B : Set V) = Submodule.span ℂ (E : Set V) ∧
    (B ∩ F).card = Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) ∧
    ∑ x ∈ B, cost x ≤
      (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ) * τ +
      ((Module.finrank ℂ ↥(Submodule.span ℂ (E : Set V)) : ℝ) -
        (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ)) * H

end R3S34PlusExpected

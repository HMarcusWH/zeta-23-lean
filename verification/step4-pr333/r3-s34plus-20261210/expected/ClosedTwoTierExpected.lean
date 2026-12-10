import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Closed literal propositions mechanically serialized after candidate
authoring from unchanged pre-body fixtures. No candidate import. -/
noncomputable section
open scoped BigOperators Classical

namespace R3S34PlusClosedExpected

def finite_two_tier_basis_expected : Prop :=
  ∀ {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (E F : Finset V) (hFE : F ⊆ E),
    ∃ B : Finset V, B ⊆ E ∧ LinearIndepOn ℂ id (B : Set V) ∧
    Submodule.span ℂ (B : Set V) = Submodule.span ℂ (E : Set V) ∧
    (B ∩ F).card = Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V))

def finite_two_tier_cost_expected : Prop :=
  ∀ {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (E F : Finset V) (hFE : F ⊆ E)
    (cost : V → ℝ) (τ H : ℝ)
    (hF : ∀ x ∈ F, cost x ≤ τ) (hE : ∀ x ∈ E, cost x ≤ H),
    ∃ B : Finset V, B ⊆ E ∧ LinearIndepOn ℂ id (B : Set V) ∧
    Submodule.span ℂ (B : Set V) = Submodule.span ℂ (E : Set V) ∧
    (B ∩ F).card = Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) ∧
    ∑ x ∈ B, cost x ≤
      (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ) * τ +
      ((Module.finrank ℂ ↥(Submodule.span ℂ (E : Set V)) : ℝ) -
        (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ)) * H

end R3S34PlusClosedExpected

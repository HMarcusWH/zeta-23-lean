import Zeta23.ExceptionalZero.ProbeGramNegativity

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
namespace OPICAUnifiedR7.ResearchTargets

def r002_same_witness_bulk_bridge : Prop :=
  ∀ (d : Type) [Fintype d] (B P : Matrix d d ℂ) (w : d → ℂ) (δ : ℝ),
    0 < δ →
    (star w ⬝ᵥ (P *ᵥ w)).re ≤ -δ →
    (star w ⬝ᵥ (B *ᵥ w)).re < δ →
    (star w ⬝ᵥ ((P+B) *ᵥ w)).re < 0

end OPICAUnifiedR7.ResearchTargets

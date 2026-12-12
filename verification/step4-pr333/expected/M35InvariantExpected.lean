import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.CompleteLattice.Finset

/-! Statement-only specification for the invariant-subspace splitting in
M35. The expected predicates and types depend only on Mathlib. -/

open Module Submodule
open scoped InnerProductSpace

namespace M35InvariantExpected

abbrev Preserves {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (action : G →* End ℂ W) (S : Submodule ℂ W) : Prop :=
  ∀ g w, w ∈ S → action g w ∈ S

abbrev IsIrreducible {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (action : G →* End ℂ W) (S : Submodule ℂ W) : Prop :=
  S ≠ ⊥ ∧ Preserves action S ∧ ∀ T : Submodule ℂ W,
    T ≤ S → Preserves action T → T = ⊥ ∨ T = S

def MinimalInvariant : Prop :=
  ∀ {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (action : G →* End ℂ W)
    (ambient : Submodule ℂ W), Preserves action ambient → ambient ≠ ⊥ →
    ∃ S : Submodule ℂ W, S ≤ ambient ∧ IsIrreducible action S

def InvariantOrthogonal : Prop :=
  ∀ {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (action : G →* End ℂ W),
    (∀ g x y, ⟪action g x, action g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ S : Submodule ℂ W, Preserves action S → Preserves action Sᗮ

def OrthogonalResidual : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ambient S : Submodule ℂ W), S ≤ ambient →
    S ⊔ (ambient ⊓ Sᗮ) = ambient

def ResidualRankDrop : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ambient S : Submodule ℂ W), S ≤ ambient → S ≠ ⊥ →
    finrank ℂ ↥(ambient ⊓ Sᗮ) < finrank ℂ ambient

def SplitInvariant : Prop :=
  ∀ {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (action : G →* End ℂ W),
    (∀ g x y, ⟪action g x, action g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ ambient : Submodule ℂ W, Preserves action ambient →
      ∃ family : Finset (Submodule ℂ W),
        (∀ S ∈ family, IsIrreducible action S) ∧
        (∀ S ∈ family, ∀ T ∈ family, S ≠ T → S ≤ Tᗮ) ∧
        (⨆ S ∈ family, S) = ambient

def EigenspaceInvariant : Prop :=
  ∀ {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (action : G →* End ℂ W) (operator : End ℂ W),
    (∀ g, operator * action g = action g * operator) →
    ∀ scalar : ℂ, Preserves action (operator.eigenspace scalar)

end M35InvariantExpected

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43EigenGroupingDefs

/-! The M43 eigencopy and grouping statements, frozen before proof intake.
The same invariant subspaces carry their actual restricted actions. A
representative is joined to each copy by an equivariant isometry. -/

open Module Submodule LinearMap
open scoped InnerProductSpace BigOperators

namespace Step4PR333Expected.M43EigenGrouping

open Zeta23Arithmetic.Research.Step4Compression.Continuation

abbrev Stable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (act : G →* End ℂ V) (S : Submodule ℂ V) : Prop :=
  ∀ (g : G) (x : V), x ∈ S → act g x ∈ S

abbrev GenuineCopy {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (act : G →* End ℂ V) (S : Submodule ℂ V) : Prop :=
  S ≠ ⊥ ∧ Stable act S ∧
    ∀ T : Submodule ℂ V, T ≤ S → Stable act T → T = ⊥ ∨ T = S

abbrev InnerPreserving {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (act : G →* End ℂ V) : Prop :=
  ∀ (g : G) (x y : V), ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ

abbrev ScalarOn {V : Type*} [AddCommGroup V] [Module ℂ V] (A : End ℂ V)
    (S : Submodule ℂ V) (t : ℝ) : Prop :=
  ∀ x ∈ S, A x = (t : ℂ) • x

def ChooseEigencopy : Prop :=
  ∀ {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (act : G →* End ℂ V) (A : End ℂ V),
    A.IsSymmetric → (∀ g, A * act g = act g * A) →
    ∀ S : Submodule ℂ V, Stable act S → (∀ x ∈ S, A x ∈ S) → S ≠ ⊥ →
      ∃ (F : Submodule ℂ V) (t : ℝ), F ≤ S ∧ GenuineCopy act F ∧ ScalarOn A F t

def PreserveResidual : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (A : End ℂ V), A.IsSymmetric →
    ∀ S F : Submodule ℂ V, (∀ x ∈ S, A x ∈ S) →
    ∀ t : ℝ, ScalarOn A F t → ∀ x ∈ S ⊓ Fᗮ, A x ∈ S ⊓ Fᗮ

def SplitEigencopies : Prop :=
  ∀ {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (act : G →* End ℂ V), InnerPreserving act →
    ∀ A : End ℂ V, A.IsSymmetric → (∀ g, A * act g = act g * A) →
    ∀ S : Submodule ℂ V, Stable act S → (∀ x ∈ S, A x ∈ S) →
      ∃ family : Finset (Submodule ℂ V),
        (∀ F ∈ family, GenuineCopy act F ∧ ∃ t : ℝ, ScalarOn A F t) ∧
        (∀ F ∈ family, ∀ J ∈ family, F ≠ J → F ≤ Jᗮ) ∧ (⨆ F ∈ family, F) = S

def RestrictedIrreducible : Prop :=
  ∀ {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (act : G →* End ℂ V) (F : Submodule ℂ V)
    (hF : GenuineCopy act F) (J : Submodule ℂ F),
    Stable (m43Restrict act F hF.2.1) J → J = ⊥ ∨ J = ⊤

def IntertwinerGram : Prop :=
  ∀ {G X Y : Type*} [Group G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (r : G →* End ℂ X) (s : G →* End ℂ Y),
    InnerPreserving r → InnerPreserving s →
    (∀ F : Submodule ℂ X, Stable r F → F = ⊥ ∨ F = ⊤) → 0 < finrank ℂ X →
    ∀ L : X ≃ₗ[ℂ] Y, (∀ g x, L (r g x) = s g (L x)) →
      ∃ t : ℝ, 0 < t ∧ ∀ x, L.toLinearMap.adjoint (L x) = (t : ℂ) • x

def UnitaryIntertwiner : Prop :=
  ∀ {G X Y : Type*} [Group G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (r : G →* End ℂ X) (s : G →* End ℂ Y),
    InnerPreserving r → InnerPreserving s →
    (∀ F : Submodule ℂ X, Stable r F → F = ⊥ ∨ F = ⊤) → 0 < finrank ℂ X →
    (∃ L : X ≃ₗ[ℂ] Y, ∀ g x, L (r g x) = s g (L x)) →
      ∃ U : X ≃ₗᵢ[ℂ] Y, ∀ g x, U (r g x) = s g (U x)

def GroupCopies : Prop :=
  ∀ {G V J : Type*} [Group G] [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (F : J → Submodule ℂ V) (act : ∀ j, G →* End ℂ (F j)),
    (∀ j, InnerPreserving (act j)) →
    (∀ j (K : Submodule ℂ (F j)), Stable (act j) K → K = ⊥ ∨ K = ⊤) →
    (∀ j, 0 < finrank ℂ (F j)) → Nonempty (M43Grouping F act)

end Step4PR333Expected.M43EigenGrouping

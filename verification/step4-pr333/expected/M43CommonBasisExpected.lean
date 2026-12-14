import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CommonBasisDefs

/-! The M43 basis assembly statements for the actual irreducible copies.
Each copy retains its own eigenvalue, and its axis order is transported
along the representative's equivariant linear isometry. -/

open Module Submodule OrthonormalBasis
open scoped InnerProductSpace BigOperators

namespace Step4PR333Expected.M43CommonBasis

open Zeta23Arithmetic.Research.Step4Compression.Continuation

abbrev OrthogonalCopies {W J : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : J → Submodule ℂ W) : Prop :=
  ∀ j k, j ≠ k → F j ≤ (F k)ᗮ

def OrthonormalVectors : Prop :=
  ∀ {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {F : J → Submodule ℂ W} {act : ∀ j, G →* End ℂ (F j)}
    (partition : M43Grouping F act),
    OrthogonalCopies F → Orthonormal ℂ (m43Vector partition)

def SpanningVectors : Prop :=
  ∀ {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {F : J → Submodule ℂ W} {act : ∀ j, G →* End ℂ (F j)}
    (partition : M43Grouping F act),
    (⨆ j, F j) = ⊤ → ⊤ ≤ Submodule.span ℂ (Set.range (m43Vector partition))

def Eigenvector : Prop :=
  ∀ {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {F : J → Submodule ℂ W} {act : ∀ j, G →* End ℂ (F j)}
    (partition : M43Grouping F act) (A : End ℂ W) (eigen : J → ℝ),
    (∀ j x, x ∈ F j → A x = (eigen j : ℂ) • x) →
    ∀ a : M43Labels partition,
      A (m43Vector partition a) = (eigen (m43Copy partition a) : ℂ) • m43Vector partition a

def RepeatedMatrixEntry : Prop :=
  ∀ {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {F : J → Submodule ℂ W} {act : ∀ j, G →* End ℂ (F j)}
    (partition : M43Grouping F act) (rho : G →* End ℂ W),
    (∀ j g (x : F j), (act j g x : W) = rho g x) →
    ∀ (b : Fin partition.r) (i : Fin (partition.m b)) (g : G)
      (v w : Fin (m43Dim partition b)),
      ⟪m43Vector partition ⟨b, v, i⟩, rho g (m43Vector partition ⟨b, w, i⟩)⟫_ℂ =
        ⟪stdOrthonormalBasis ℂ (F (partition.rep b)) v,
          act (partition.rep b) g (stdOrthonormalBasis ℂ (F (partition.rep b)) w)⟫_ℂ

end Step4PR333Expected.M43CommonBasis

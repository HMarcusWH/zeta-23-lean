import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Independent statement of the finite-dimensional kernel charge in M47,
§2. The expected types have no imports from the candidate proof. -/
noncomputable section
open Module Finset LinearMap Submodule
open scoped BigOperators

namespace M47FrameRankExpected

def FamilyMass : Prop :=
  ∀ {C V ι κ : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [FiniteDimensional ℂ C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [Fintype κ]
    (K : C →ₗ[ℂ] V) (b : OrthonormalBasis ι ℂ C) (u : κ → C),
    Orthonormal ℂ u → (∑ j, ‖K (u j)‖ ^ 2) ≤ ∑ i, ‖K (b i)‖ ^ 2

def KernelRank : Prop :=
  ∀ {C V W ι : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [FiniteDimensional ℂ C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype ι]
    (A K : C →ₗ[ℂ] V) (B : C →ₗ[ℂ] W) (b : OrthonormalBasis ι ℂ C),
    (∀ x ∈ B.ker, ‖A x‖ ^ 2 = ‖K x‖ ^ 2) →
      (finrank ℂ C : ℝ) - (∑ i, ‖(A.adjoint ∘ₗ A - 1) (b i)‖) -
        (∑ i, ‖K (b i)‖ ^ 2) ≤ (finrank ℂ B.range : ℝ)

def GoodImageRank : Prop :=
  ∀ {C V ι : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [FiniteDimensional ℂ C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι]
    (A : C →ₗ[ℂ] V) (R : End ℂ V) (b : OrthonormalBasis ι ℂ C),
      (finrank ℂ C : ℝ) - (∑ i, ‖(A.adjoint ∘ₗ A - 1) (b i)‖) -
        (∑ i, ‖(1 - R) (A (b i))‖ ^ 2) ≤ (finrank ℂ (R ∘ₗ A).range : ℝ)

end M47FrameRankExpected

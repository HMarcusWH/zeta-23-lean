import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
R2-01 supplemental literal expectation, authored before any R2 proof edit.
It imports Mathlib only and does not mention a candidate declaration or alias.
This is a new supplemental expectation, not an original frozen contract.
-/
noncomputable section
open Module Finset LinearMap
open scoped InnerProductSpace BigOperators

namespace R2S3Expected

def KernelRank.{uC,uV,uW,uI} : Prop :=
  ∀ {C : Type uC} {V : Type uV} {W : Type uW} {ι : Type uI}
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [FiniteDimensional ℂ C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [Fintype ι]
    (A K : C →ₗ[ℂ] V) (B : C →ₗ[ℂ] W)
    (b : OrthonormalBasis ι ℂ C)
    (hker : ∀ x ∈ B.ker, ‖A x‖^2 = ‖K x‖^2),
    (finrank ℂ C : ℝ) - (∑ i, ‖(A.adjoint ∘ₗ A - 1) (b i)‖) -
      (∑ i, ‖K (b i)‖^2) ≤ (finrank ℂ B.range : ℝ)

end R2S3Expected

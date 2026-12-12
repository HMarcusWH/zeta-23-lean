import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Proposition for the compressed-frame estimate in §2 of the M42 report.
This expected source imports only the Mathlib spaces and operators appearing
in the statement. -/

noncomputable section
open Module LinearMap
open scoped InnerProductSpace BigOperators

namespace M42FrameChargeExpected

def ProjectorExcess.{uC, uW, uV, uI, uJ} : Prop :=
  ∀ {C : Type uC} {W : Type uW} {V : Type uV} {I : Type uI} {J : Type uJ}
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [FiniteDimensional ℂ C]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Fintype I] [Fintype J]
    (A : C →ₗ[ℂ] V) (B : C →ₗ[ℂ] W), (∀ x, ‖B x‖ ≤ ‖A x‖) →
    ∀ (basis : OrthonormalBasis I ℂ C) (tests : J → W), Orthonormal ℂ tests →
      (∑ j, ‖B.adjoint (tests j)‖ ^ 2) ≤
        (∑ j, ‖B.range.starProjection (tests j)‖ ^ 2) +
          ∑ i, ‖(A.adjoint ∘ₗ A - 1) (basis i)‖

end M42FrameChargeExpected

import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

/-! M28: the strong direct spectral witness.  This definition does not
assert existence.  Preserve the literal source ranges and the quartic defect.
No physical theta metric or isotypic decomposition is asserted. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters
open scoped Matrix ComplexOrder BigOperators
open scoped Fint
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3

/-- The half-threshold certificate needed for the same-family joint budget. -/
def StrongHalfCoverage (D : Data P) : Prop :=
  ∃ (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (T : D.G → Matrix (Fin D.rowDim) (Fin (finrank ℂ D.Column)) ℂ)
    (Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    (H : Submodule ℂ (Fin D.rowDim → ℂ))
    (S : Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
    0 < D.rowDim ∧ 0 < finrank ℂ D.Column ∧ 1000 ≤ D.b ∧
    (∀ i, LinearMap.range (T i).mulVecLin =
      (D.projectedPoincare i).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ))) ∧
    (∀ i, IsRangeProjection (Q i) (LinearMap.range (T i).mulVecLin)) ∧
    IsRangeProjection S H ∧
    (averageProjection Q - ((finrank ℂ D.Column : ℝ)/(2*D.rowDim)) • S).PosSemidef ∧
    (1-103/D.b^4)*(D.rowDim:ℝ) ≤ finrank ℂ H

end Zeta23Arithmetic.Research.Step4Compression.Continuation

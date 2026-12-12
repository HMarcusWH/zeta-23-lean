import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters
open scoped Matrix ComplexOrder BigOperators Fint
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Step4PR333Expected.ContinuationCoverage

def ThreeQuarterCoverage : Prop :=
  ∀ (P : Parameters) (D : Data P)
    (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (T : D.G → Matrix (Fin D.rowDim) (Fin (finrank ℂ D.Column)) ℂ)
    (Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    (H : Submodule ℂ (Fin D.rowDim → ℂ))
    (S : Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
    0<D.rowDim → 0<finrank ℂ D.Column → 1000≤D.b →
    (∀ i, LinearMap.range (T i).mulVecLin =
      (D.projectedPoincare i).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ))) →
    (∀ i, IsRangeProjection (Q i) (LinearMap.range (T i).mulVecLin)) →
    IsRangeProjection S H →
    (averageProjection Q - (3*(finrank ℂ D.Column:ℝ)/(4*D.rowDim)) • S).PosSemidef →
    (1-400/D.b^4)*(D.rowDim:ℝ) ≤ finrank ℂ H → SourceSpectralCoverage D

end Step4PR333Expected.ContinuationCoverage

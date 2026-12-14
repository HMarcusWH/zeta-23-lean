import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42SpectralTrace
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47HilbertCoordinates
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

/-! Statement-only fixtures for the direct spectral and enough-forms receipts.
The imported average and coordinate definitions are prior source identities. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap OrthonormalBasis Real
open scoped InnerProductSpace Matrix BigOperators ComplexOrder Fint
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace Step4PR333Expected.M47DirectS3
universe w u i

def HalfSpectrum : Prop :=
  ∀ {P} (D : Data P),
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    0 < D.rowDim ∧ 0 < finrank ℂ D.Column ∧ 1000 ≤ D.b ∧
    ∃ H : Submodule ℂ D.rows,
      (1 - 80 / D.b ^ 4) * (D.rowDim : ℝ) ≤ finrank ℂ H ∧
      ∀ x : D.rows, ((finrank ℂ D.Column : ℝ) / (2 * D.rowDim)) * ‖H.starProjection (𝕜 := ℂ) x‖ ^ 2 ≤
        (∑ s : D.G, ‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) x) (D.projectedPoincare s).range‖ ^ 2) /
          (Fintype.card D.G : ℝ)

def RectangularRange : Prop :=
  ∀ {W : Type w} {C : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [AddCommGroup C] [Module ℂ C] {d c : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ W) (p : Basis (Fin c) ℂ C) (A : C →ₗ[ℂ] W),
    LinearMap.range (A.toMatrix p b.toBasis).mulVecLin = A.range.map (m47Coord b).toLinearMap

def MatrixPSD : Prop :=
  ∀ {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ W) (A : End ℂ W),
    A.IsSymmetric → (∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re) → (m47Matrix b A).PosSemidef

def MatrixAverage : Prop :=
  ∀ {W : Type w} {I : Type i} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype I] [Nonempty I] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ W) (R : I → Submodule ℂ W),
    averageProjection (fun s => m47Matrix b (R s).starProjection.toLinearMap) =
      m47Matrix b (m42Average R)

def MatrixCoverage : Prop :=
  ∀ {W : Type w} {I : Type i} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype I] [Nonempty I] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ W) (R : I → Submodule ℂ W) (H : Submodule ℂ W) (μ : ℝ),
    (∀ x : W, μ * ‖H.starProjection x‖ ^ 2 ≤
      (∑ s : I, ‖(R s).starProjection x‖ ^ 2) / (Fintype.card I : ℝ)) →
    (averageProjection (fun s => m47Matrix b (R s).starProjection.toLinearMap) -
      μ • m47Matrix b H.starProjection.toLinearMap).PosSemidef

def DataSpectralCoverage : Prop := ∀ {P} (D : Data P), SourceSpectralCoverage D

def DirectSpectral : Prop := data_projected_orbit_coverage_target

def DistinctGain102 : Prop :=
  ∀ {P} (D : Data P) (t : Finset D.G),
    (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) : ℝ) < (1 - 102 / D.b ^ 4) * D.rowDim →
    ∃ i ∉ t, (19 / 20 : ℝ) * ((finrank ℂ D.Column : ℝ) / D.rowDim) *
      ((1 - 102 / D.b ^ 4) * D.rowDim - finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)) ≤
      (finrank ℂ ↥(⨆ s ∈ insert i t, (D.projectedPoincare s).range) : ℝ) -
        finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

def DistinctGain103 : Prop :=
  ∀ {P} (D : Data P) (t : Finset D.G),
    (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) : ℝ) < (1 - 103 / D.b ^ 4) * D.rowDim →
    ∃ i ∉ t, (19 / 20 : ℝ) * ((finrank ℂ D.Column : ℝ) / D.rowDim) *
      ((1 - 103 / D.b ^ 4) * D.rowDim - finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)) ≤
      (finrank ℂ ↥(⨆ s ∈ insert i t, (D.projectedPoincare s).range) : ℝ) -
        finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

def RowRatioSix : Prop :=
  ∀ {P} (D : Data P), (1 - 6 / D.b ^ 4) * (finrank ℂ D.Column : ℝ) ≤ D.rowDim

def StrongSelection : Prop :=
  ∀ {P} (D : Data P), ∃ t : Finset D.G,
    (t.card : ℝ) * finrank ℂ D.Column ≤
      (80 / 19 : ℝ) * D.rowDim * Real.log D.b + finrank ℂ D.Column ∧
    (1 - 104 / D.b ^ 4) * D.rowDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

def DataExactEnough : Prop := ∀ {P} (D : Data P), ExactEnough D

def DirectEnough : Prop := enough_forms_via_projected_coverage_direct_target

end Step4PR333Expected.M47DirectS3

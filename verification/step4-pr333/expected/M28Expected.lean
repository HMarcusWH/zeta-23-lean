import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! Proposed independent-file statement challenges, not an independent review
or elaborated expected-type digest.  Imports only the older frozen definitions.
The candidate's new definition is repeated locally to expose its fields. -/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters InnerProductSpace
open scoped Matrix ComplexOrder BigOperators
open scoped Fint
namespace Step4PR333Expected.ContinuationM28
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Continuation

def HalfCoverage (D : Data P) : Prop :=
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

def ColumnCharge : Prop := ∀ {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : ι → V), (∀ i, ‖u i‖≤1) →
    (∑ i, (⟪u i,v i⟫_ℂ).re)≤∑ i, ‖v i‖

def HalfTail : Prop := ∀ (a d t e x : ℝ),
    0<a → 0<d → 0≤t → 0≤e →
    a*(t-Real.sqrt (19*e*d*t)-(1001/1000:ℝ)*e*d)≤x →
    x≤a*(t/2) → t≤81*e*d

def SameFamilyLimits : Prop := ∀ (b ell c d q n : ℝ),
    1000≤b → 0<c → 0<d → c≤2*d → 64≤ell → ell=Real.log b →
    q*c≤(80/19:ℝ)*d*ell+c → (1-104/b^4)*d≤n →
    q≤Real.log (1/(1/b^4))/(c/(2*d)) ∧
    d-103*d/b^4-(1/b^4)*d≤n

def JointTolerance : Prop := ∀ (b ell c d q L H budget : ℝ),
    1000≤b → 0<d → c≤2*d → 64≤ell → 1≤L → 0≤budget →
    L=ell*budget → |H|≤b^3 → q*c≤(80/19:ℝ)*d*ell+c →
    (103*d/b^4+(1/b^4)*d)*max (ell*L+b^3/4-H-L) 0 +
      2*q*c*budget≤d*(ell*L-3*L)

def HalfOfDiagonalTrace : Prop := ∀ (P : Parameters) (D : Data P)
    (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (T : D.G → Matrix (Fin D.rowDim) (Fin (finrank ℂ D.Column)) ℂ)
    (Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    («λ» : Fin D.rowDim → ℝ),
    0<D.rowDim → 0<finrank ℂ D.Column → 1000≤D.b →
    (∀ i, LinearMap.range (T i).mulVecLin =
      (D.projectedPoincare i).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ))) →
    (∀ i, IsRangeProjection (Q i) (LinearMap.range (T i).mulVecLin)) →
    (∀ i, 0≤«λ» i) →
    averageProjection Q = Matrix.diagonal (fun i => («λ» i : ℂ)) →
    (let a := (finrank ℂ D.Column:ℝ)/D.rowDim
     let low := Finset.univ.filter (fun i=>«λ» i<a/2)
     let t := (low.card:ℝ)
     let ε := (D.b^4)⁻¹
     a*(t-Real.sqrt (19*ε*D.rowDim*t)-(1001/1000:ℝ)*ε*D.rowDim)≤
       ∑ i ∈ low,«λ» i) → HalfCoverage D

def DirectOfHalf : Prop := ∀ (P : Parameters) (D : Data P),
    HalfCoverage D → SourceSpectralCoverage D

def JointCoverageOfHalf : Prop := ∀ (P : Parameters) (D : Data P),
    HalfCoverage D → SourceCoverage D ((finrank ℂ D.Column:ℝ)/(2*D.rowDim))
      (103*(D.rowDim:ℝ)/D.b^4) (1/D.b^4) ∧
    (finrank ℂ D.Column:ℝ)≤2*D.rowDim

def JointReceipts : Prop := ∀ (P : Parameters) (D : Data P),
    HalfCoverage D → PaidStrongCompletion D → JointQuotientReceipt D ∧ JointDefectReceipt D

def JointSuppliers : Prop :=
    (∀ (P : Parameters) (D : Data P), HalfCoverage D) →
    (∀ (P : Parameters) (D : Data P), PaidStrongCompletion D) →
    JointQuotientSupplier ∧ JointDefectSupplier

end Step4PR333Expected.ContinuationM28

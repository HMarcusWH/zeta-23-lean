import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! Source-matched coverage and same-family completion targets. These
definitions make the arithmetic hypotheses visible, but do not establish
the existence of any of the witnesses. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace Fint
namespace Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S3

def SourceCoverage (D : Data P) (μ r ε : ℝ) : Prop :=
  ∃ (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (R : D.G → Submodule ℂ (Fin D.rowDim → ℂ))
    (Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    (H : Submodule ℂ (Fin D.rowDim → ℂ))
    (S : Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
    (∀ i, R i = (D.projectedPoincare i).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ))) ∧
    (∀ i, IsRangeProjection (Q i) (R i)) ∧ IsRangeProjection S H ∧
    0 < μ ∧ μ ≤ 1 ∧ 0 ≤ r ∧ 0 < ε ∧ ε < 1 ∧
    (averageProjection Q - μ • S).PosSemidef ∧
    (D.rowDim : ℝ) - r ≤ finrank ℂ H

def SourceSpectralCoverage (D : Data P) : Prop :=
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
    (averageProjection Q - ((finrank ℂ D.Column : ℝ)/(4*D.rowDim)) • S).PosSemidef ∧
    (1-2/D.b^2)*(D.rowDim:ℝ) ≤ finrank ℂ H

def JointShortReceipt (D : Data P) (r ε : ℝ) (q : ℕ) : Prop :=
  ∃ (t : Finset D.G), t.card ≤ q ∧
    ∃ (n : ℕ) (y : Fin n → D.rows) (δ : ℝ),
      LinearIndependent ℂ y ∧
      n = finrank ℂ ↥(⨆ i ∈ t, (D.projectedPoincare i).range) ∧
      (∀ i, y i ∈ (⨆ s ∈ t, (D.projectedPoincare s).range)) ∧
      (D.rowDim:ℝ)-r-ε*D.rowDim ≤ n ∧
      δ ≤ t.card * finrank ℂ D.Column * D.budget ∧ D.IndexLe y δ ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
        exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

/-- The selected short rows y and their full completion z are fixed before
all conjugates and local embeddings. The determinant price and both local
recombinations are actual source predicates, not arbitrary height numbers. -/
def FullQuotientCompletion (D : Data P) (n k : ℕ)
    (y : Fin n → D.rows) (V δ Q g : ℝ) : Prop :=
  ∃ (z : Fin k → D.rows) (θ : PrimePadicIso → D.MFoldTwist)
    (γ : PrimePadicIso → ℂ) (e : ℕ → ℝ)
    (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) →
      Set (LevelPlaces.LevelForm _ _ (D.lastLevelChar (θ ι)) D.columnsY (D.lastEntry D.m))),
    Function.Injective (D.Θ 1) ∧ LinearIndependent ℂ (y ⊕ᵥ z) ∧
    D.rowDim = n+k ∧ D.IsFitFamily θ ∧
    D.𝔷 (1:D.MFoldTwist) ≠ 0 ∧ (∀ ι, D.𝔷 (θ ι) ≠ 0) ∧
    HeightLe (2*D.rowDim*(2*(D.logB*D.budget)-D.mainHeight))
      (fun ι=>D.𝔷 (1:D.MFoldTwist)^2/D.𝔷 (θ ι)^2) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) ∧
    (∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp Q) ∧
    (∀ ι, γ ι ≠ 0) ∧ HeightLe g (fun ι=>(‖γ ι‖^2:)⁻¹) ∧
    (∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ) ∧
    (∀ ι j, ∀ x∈Λ ι (j.comp (starRingEnd ℂ)), ∀ w∈Λ ι j, ‖j ⟪x,w⟫_ℂ‖ ≤ 1) ∧
    (∀ ι j, ∃ m : Matrix (Fin n⊕Fin k) (Fin n⊕Fin k) ℂ,
      exp (-e ι.1)*‖j (γ ι)‖^k ≤ ‖j m.det‖ ∧
      ∀ i, ∑ l,m i l • D.Θ (θ ι) ((y ⊕ᵥ z) l) ∈ Λ ι j)

def JointQuotientReceipt (D : Data P) : Prop :=
  ∃ (μ r ε : ℝ), SourceCoverage D μ r ε ∧
    ∃ (t : Finset D.G) (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
      t.card ≤ Nat.ceil (log (1/ε)/μ) ∧ 0 < n ∧ n+k = D.rowDim ∧
      LinearIndependent ℂ y ∧
      n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) ∧
      (∀ i, y i ∈ (⨆ s ∈ t, (D.projectedPoincare s).range)) ∧
      (D.rowDim:ℝ)-r-ε*D.rowDim ≤ n ∧
      δ ≤ t.card * finrank ℂ D.Column * D.budget ∧ D.IndexLe y δ ∧
      V ≤ n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      k*(D.logB^2*D.budget-D.mainHeight-D.logB*D.budget)+Q+k*g+2*δ ≤
        D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget))

def JointQuotientSupplier : Prop := ∀ (P : Parameters) (D : Data P), JointQuotientReceipt D

def FullQuotientSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
      0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      V≤n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+Q+k*g-k*D.mainHeight≤
        n*(D.logB^2*D.budget)

def FullAggregateSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ J Q g : ℝ),
      0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      V+2*δ≤n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)+J ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+J+Q+k*g-k*D.mainHeight≤
        n*(D.logB^2*D.budget)

end Zeta23Arithmetic.Research.Step4Compression.S34

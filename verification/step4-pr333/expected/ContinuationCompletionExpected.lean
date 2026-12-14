import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Step4PR333Expected.ContinuationCompletion

def GeneratorSpan (D : Data P) : Prop :=
  ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2*D.m*D.m) (c ·) ∧
    span ℂ {y : D.principalForms (D.spaceY 0) |
      (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
        (c ϑ/c 1:ℂ) • D.iotaAtLevel ϑ y ∈ integralForms (l:=l) ι) ∧
      ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤
        exp (D.x₁^2*D.b^2)} = ⊤

def DefectFromQuotient : Prop := ∀ (P : Parameters) (D : Data P)
  (n k : ℕ) (y : Fin n → D.rows) (V δ Q g K J : ℝ),
  FullQuotientCompletion D n k y V δ Q g → Q+(k:ℝ)*g ≤ (k:ℝ)*K+J →
  FullDefectCompletion D n k y V δ K J

def QuotientFromIntegral : Prop := ∀ (P : Parameters) (D : Data P) (n k : ℕ)
    (y : Fin n → D.rows) (z : Fin k → D.rows) (V δ Q g : ℝ)
    (θ : PrimePadicIso → D.MFoldTwist) (γ : PrimePadicIso → ℂ),
    LinearIndependent ℂ (y ⊕ᵥ z) → D.rowDim=n+k → D.IsFitFamily θ →
    D.IndexLe y δ → (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    (∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp Q) →
    (∀ ι, γ ι ≠ 0) → HeightLe g (fun ι=>(‖γ ι‖^2:)⁻¹) →
    (∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) (a : Fin k),
      γ ι • D.Θ (θ ι) (z a) ∈ integralForms ⟨j⟩) →
    FullQuotientCompletion D n k y V δ Q g

def FullDefect : Prop := ∀ (P : Parameters) (D : Data P) (n : ℕ)
  (y : Fin n → D.rows) (V δ : ℝ), GeneratorSpan D → LinearIndependent ℂ y →
  D.IndexLe y δ → (∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V) →
  ∃ k : ℕ, D.rowDim=n+k ∧ FullDefectCompletion D n k y V δ (D.b^3/4) 0

def ExactLongFromGenerators : Prop := ∀ (P : Parameters) (D : Data P),
  GeneratorSpan D → ExactLong D

def AttributedGenerators : Prop := ∀ {P : Parameters} (D : Data P), GeneratorSpan D

def AttributedLong : Prop := ∀ {P : Parameters} (D : Data P), ExactLong D

end Step4PR333Expected.ContinuationCompletion

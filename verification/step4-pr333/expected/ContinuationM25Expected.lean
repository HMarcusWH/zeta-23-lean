import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions

/-! Proposed independent statement sources, not yet frozen in a commit or
elaborated. Imports definition-only M25 module, never the M25 candidate
proof modules. The generator statement is repeated literally so a challenge
cannot silently replace a premise by an attributed proof value. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.ContinuationM25

def GeneratorSpan (D : Data P) : Prop :=
  ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2*D.m*D.m) (c ·) ∧
    span ℂ {y : D.principalForms (D.spaceY 0) |
      (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
        (c ϑ/c 1:ℂ) • D.iotaAtLevel ϑ y ∈ integralForms (l:=l) ι) ∧
      ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤
        exp (D.x₁^2*D.b^2)} = ⊤

def ExplicitScalePrice : Prop :=
  ∀ (X U ell m t : ℝ), 0≤X → 1000000*X≤U → 1000000*U≤ell →
    0 ≤ m → 0 ≤ t → m ≤ 2*exp (X/2) → t ≤ 15*exp (5*X) → 1000 ≤ exp ell →
    exp X^99+exp U^2*(exp ell)^2+4*m^2*t*exp X^999≤(exp ell)^3/8

def DataScalePrice : Prop := ∀ (P : Parameters) (D : Data P),
    D.x^99+D.x₁^2*D.b^2+((2*D.m*D.m:ℕ):ℝ)*(2*(D.t:ℝ)*D.x^999)≤D.b^3/8

def SchurPrice : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows) (z : Fin k → D.rows) (β : ℝ),
    (∀ σ a, (D.Θ 1 (z a)).normSqAt σ ≤ exp β) →
    ∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp ((k:ℝ)*β)

def CommonQuotient : Prop :=
  ∀ (P : Parameters) (D : Data P) (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ),
    GeneratorSpan D → LinearIndependent ℂ y → D.IndexLe y δ →
    (∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V) →
    ∃ (k : ℕ) (Q g : ℝ), D.rowDim=n+k ∧ FullQuotientCompletion D n k y V δ Q g ∧
      Q+(k:ℝ)*g≤(k:ℝ)*(D.b^3/4)

def DefectOfPaidQuotient : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
    FullQuotientCompletion D n k y V δ Q g → Q+(k:ℝ)*g≤(k:ℝ)*(D.b^3/4) →
      FullDefectCompletion D n k y V δ (D.b^3/4) 0

def PairedLower : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
    FullQuotientCompletion D n k y V δ Q g →
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g

def ExactLongOfGenerators : Prop := ∀ (P : Parameters) (D : Data P), GeneratorSpan D → ExactLong D

def RawMainHeight : Prop := ∀ (P : Parameters) (D : Data P), |D.mainHeight| ≤ D.b^3

def PaidStrong : Prop :=
  ∀ (P : Parameters) (D : Data P), 0<D.rowDim → (finrank ℂ D.Column:ℝ)≤2*D.rowDim →
    StrongShortFamily D → GeneratorSpan D → PaidStrongCompletion D

def SuppliersOfCommon : Prop :=
  (∀ (P : Parameters) (D : Data P), PaidStrongCompletion D) →
    FullQuotientSupplier ∧ FullAggregateSupplier ∧ FullDefectSupplier

def StarTwelveOfCommon : Prop := ∀ (P : Parameters) (D : Data P),
    PaidStrongCompletion D → D.m*D.remainder≤12*(D.logB*D.budget)

def AttributedCommon : Prop := ∀ (P : Parameters) (D : Data P), PaidStrongCompletion D

def AttributedSuppliers : Prop := FullQuotientSupplier ∧ FullAggregateSupplier ∧ FullDefectSupplier

def AttributedStarTwelve : Prop := ∀ (P : Parameters) (D : Data P), D.m*D.remainder≤12*(D.logB*D.budget)

def AttributedExactCovolume : Prop := ExactCovolumeSupplier

end Step4PR333Expected.ContinuationM25

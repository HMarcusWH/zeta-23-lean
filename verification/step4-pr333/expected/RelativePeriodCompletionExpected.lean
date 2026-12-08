import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData

/-! Exact M49 generator tests and projected spans stated from the receipt
data. This file has no import of the relative completion construction. -/
noncomputable section
open Real Matrix Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped BigOperators Matrix
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.RelativePeriodCompletion

def generators {P : Parameters} (D : Data P) (c : D.MFoldTwist → ℂˣ) :
    Set (D.principalForms (D.spaceY 0)) :=
  {φ | (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
          (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ φ ∈ integralForms (l := l) ι) ∧
       ∀ (σ : ℂ ≃+* ℂ) g,
          weylNormSq (σ ∘ (D.ι .one φ).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)}

def Construct : Prop :=
  ∀ {P : Parameters} (D : Data P) {n : ℕ} (y : Fin n → D.rows) (V δ : ℝ),
    LinearIndependent ℂ y → D.IndexLe y δ →
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    ∀ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) →
      span ℂ (Set.range y ∪ D.goodProjTranslate 1 '' generators D c) = ⊤ →
      ∃ w : M49FixedCompletion D n y V δ, w.period = c

def Recover : Prop :=
  ∀ {P : Parameters} (D : Data P) {n : ℕ} (y : Fin n → D.rows) {V δ : ℝ}
    (w : M49FixedCompletion D n y V δ),
    span ℂ (Set.range y ∪ D.goodProjTranslate 1 '' generators D w.period) = ⊤

def Supply : Prop :=
  (∀ (P : Parameters) (D : Data P), Nonempty (M49TaggedReceipt D)) ↔
    ∀ (P : Parameters) (D : Data P), ∃ p : M48StrongPrefix D,
      ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧
        span ℂ (Set.range p.w.basis.y ∪ D.goodProjTranslate 1 '' generators D c) = ⊤

end Step4PR333Expected.RelativePeriodCompletion

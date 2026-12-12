import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.New.Exchange.CrudeRows

/-! Expected statements for the period calculation and its shared-family
consequence, stated directly from the arithmetic inputs and receipt data. -/
noncomputable section
open Real Finset Fintype Module Space Data Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.PeriodTraceWitness

def Local : Prop :=
  ∀ {P : Parameters} (D : Data P), ∃ N ≠ (0 : ℕ), (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∀ {ϑ n} {Λ : GridDatum ϑ} {y p} [Fact p.Prime] [PadicPlace p],
      IsTidy n (D.path D.m) Λ → FixedByEndLevels ϑ y → p.Coprime ϑ.levelNorm →
      (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
      (N : ℂ) * endPeriod Λ y ∈ embValRing

def Arch : Prop :=
  ∀ {P : Parameters} (D : Data P) {Λ : GridDatum (1 : D.MFoldTwist)} {y},
    IsTidy (4 * D.m + 2 * D.m * D.m) (D.path D.m) Λ →
    FixedByEndLevels 1 y → ∀ (σ : ℂ ≃+* ℂ) {B : Bool → ℝ},
    (∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) →
    ‖σ (endPeriod Λ y)‖ ≤ exp (25 * D.x ^ 100 * D.b ^ 2) * √(B false) * √(B true)

def Span : Prop :=
  ∀ {P : Parameters} (D : Data P), ∃ c : D.MFoldTwist → ℂˣ,
    D.CostsSquares (2 * D.m * D.m) (c ·) ∧
      span ℂ {φ : D.principalForms (D.spaceY 0) |
        (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
          (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ φ ∈ integralForms (l := l) ι) ∧
        ∀ (σ : ℂ ≃+* ℂ) g,
          weylNormSq (σ ∘ (D.ι .one φ).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)} = ⊤

def CommonPeriod : Prop :=
  ∀ {P : Parameters} (D : Data P), ∃ c : D.MFoldTwist → ℂˣ,
    D.CostsSquares (2 * D.m * D.m) (c ·) ∧
    ∀ {n : ℕ} (y : Fin n → D.rows),
      span ℂ (Set.range y ∪ D.goodProjTranslate 1 '' {φ : D.principalForms (D.spaceY 0) |
        (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
          (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ φ ∈ integralForms (l := l) ι) ∧
        ∀ (σ : ℂ ≃+* ℂ) g,
          weylNormSq (σ ∘ (D.ι .one φ).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)}) = ⊤

def Prefix : Prop :=
  (∀ (P : Parameters) (D : Data P), Nonempty (M49TaggedReceipt D)) ↔
    ∀ (P : Parameters) (D : Data P), Nonempty (M48StrongPrefix D)

def Supply : Prop :=
  ∀ (P : Parameters) (D : Data P), Nonempty (M49TaggedReceipt D)

end Step4PR333Expected.PeriodTraceWitness

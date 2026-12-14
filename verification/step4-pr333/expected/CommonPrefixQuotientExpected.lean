import Zeta23Arithmetic.Research.Step4Compression.S4Q.CommonPrefixQuotientData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.RelativePeriodCompletion

/-!
S4Q_COMMON_PREFIX_EXPECTED_SOURCE_UNCOMPILED

Independently stated expected propositions for the common-prefix receipts:
Fixed, Common and Trace. No new common-prefix proof module is imported.

Freeze the data and these expected statements before introducing the new
proof bodies. This is uncompiled expected source, not a compiler receipt,
proof digest, dependency certificate, or supplier-admission decision.

The period and fitted family are chosen before the quantified prefixes.
Each receipt keeps the literal supplied y, V and delta. The quantifiers
include the empty prefix; no positivity assumption on n is added.
-/

noncomputable section

open Real Function Parameters Data Space Submodule
open LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S4Q

namespace Step4PR333Expected.CommonPrefixQuotient

/-- Complete the supplied prefix with the supplied period and fit. -/
def Fixed : Prop :=
  ∀ {P : Parameters} {n : ℕ}
    (D : Data P)
    (c : D.MFoldTwist → ℂˣ)
    (θ : PrimePadicIso → D.MFoldTwist),
    D.IsFitFamily θ →
    ∀ (y : Fin n → D.rows) (V δ : ℝ),
      LinearIndependent ℂ y →
      D.IndexLe y δ →
      (∀ (σ : ℂ ≃+* ℂ),
        covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
      D.CostsSquares (2 * D.m * D.m)
        (fun ϑ => (c ϑ : ℂ)) →
      span ℂ
        (Set.range y ∪
          D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤ →
      Nonempty (CommonPrefixQuotientReceipt D c θ n y V δ)

/-- One period admits one fitted family before every eligible prefix. -/
def Common : Prop :=
  ∀ {P : Parameters}
    (D : Data P)
    (c : D.MFoldTwist → ℂˣ),
    D.CostsSquares (2 * D.m * D.m)
      (fun ϑ => (c ϑ : ℂ)) →
    (∀ {n : ℕ} (y : Fin n → D.rows),
      span ℂ
        (Set.range y ∪
          D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤) →
    ∃ θ : PrimePadicIso → D.MFoldTwist,
      D.IsFitFamily θ ∧
      ∀ {n : ℕ} (y : Fin n → D.rows) (V δ : ℝ),
        LinearIndependent ℂ y →
        D.IndexLe y δ →
        (∀ (σ : ℂ ≃+* ℂ),
          covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
        Nonempty (CommonPrefixQuotientReceipt D c θ n y V δ)

/-- The retained trace chooses one period and one fit for every eligible
prefix; the actual short-prefix estimates remain explicit inputs. -/
def Trace : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ (c : D.MFoldTwist → ℂˣ)
      (θ : PrimePadicIso → D.MFoldTwist),
      D.CostsSquares (2 * D.m * D.m)
        (fun ϑ => (c ϑ : ℂ)) ∧
      D.IsFitFamily θ ∧
      ∀ {n : ℕ} (y : Fin n → D.rows) (V δ : ℝ),
        LinearIndependent ℂ y →
        D.IndexLe y δ →
        (∀ (σ : ℂ ≃+* ℂ),
          covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
        Nonempty (CommonPrefixQuotientReceipt D c θ n y V δ)

end Step4PR333Expected.CommonPrefixQuotient

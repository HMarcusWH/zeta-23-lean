import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData

/-! Statement-only fixture for the selected nonempty period complement. -/
noncomputable section

open Real Module Space Data Parameters LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace M54SharpPeriodExpected

def SelectedPeriod : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (volume loss : ℝ),
    LinearIndependent ℂ rows → n < D.rowDim → D.IndexLe rows loss →
    (∀ σ : ℂ ≃+* ℂ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp volume) →
    ∃ completion : M49FixedCompletion D n rows volume loss,
      ∀ (i : Fin completion.k) (σ : ℂ ≃+* ℂ) x,
        weylNormSq (σ ∘ (D.ι .one (completion.generator i)).1 x) ≤
          exp (3 * D.x ^ 200 * D.b ^ 2)

end M54SharpPeriodExpected

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData
import Zeta23Arithmetic.New.Endgame.ShortAndEnough

/-! Statement fixtures for the empty- and nonempty-quotient branches of M53.
They import the previously stated fixed-completion interface only. The empty
branch needs a literal full-rank prefix. The nonempty branch must supply the
retained period arithmetic to construct the same completion record. -/

noncomputable section

open Real Module Parameters LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace M53ActualCompletionExpected

def EmptyFixedCompletion : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (volume loss : ℝ),
    LinearIndependent ℂ rows → D.rowDim = n → D.IndexLe rows loss →
    (∀ σ : ℂ ≃+* ℂ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp volume) →
    ∃ completion : M49FixedCompletion D n rows volume loss, completion.k = 0

def FullRankLower : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (volume loss : ℝ),
    LinearIndependent ℂ rows → D.rowDim = n → D.IndexLe rows loss →
    (∀ σ : ℂ ≃+* ℂ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp volume) →
    (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤ volume + 2 * loss

def NonemptyPeriodCompletion : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (volume loss : ℝ),
    LinearIndependent ℂ rows → n < D.rowDim → D.IndexLe rows loss →
    (∀ σ : ℂ ≃+* ℂ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp volume) →
    Nonempty (M49FixedCompletion D n rows volume loss)

end M53ActualCompletionExpected

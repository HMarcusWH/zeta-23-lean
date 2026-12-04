import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22DefectCompletionCandidate
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Independent statements of the archived M49 direct long and same-receipt projections. -/
noncomputable section
open Real Matrix Finset Module Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M49RemainingReceivers

def LongFiveHalves : Prop :=
  ∀ {P : Parameters} (D : Data P), PeriodGeneratorSpan D →
    ∀ (n : ℕ) (y : Fin n → D.rows) (δ V : ℝ),
    LinearIndependent ℂ y → (1 - 4 / D.b^2) * D.rowDim ≤ n →
    D.IndexLe y δ → (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    (D.rowDim : ℝ) * (D.mainHeight - (5/2 : ℝ) * (D.logB * D.budget)) ≤ V + 2 * δ

def ExactLongDirect : Prop :=
  ∀ {P : Parameters} (D : Data P), PeriodGeneratorSpan D → ExactLong D

def PaidOfTagged : Prop :=
  ∀ {P : Parameters} (D : Data P), M49TaggedReceipt D → PaidStrongCompletion D

def SelectedLowerOfTagged : Prop :=
  ∀ {P : Parameters} (D : Data P), M49TaggedReceipt D →
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
      0 < n ∧ n + k = D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      D.rowDim * (D.mainHeight - 2 * (D.logB * D.budget)) ≤ V + 2 * δ + Q + k * g

end Step4PR333Expected.M49RemainingReceivers

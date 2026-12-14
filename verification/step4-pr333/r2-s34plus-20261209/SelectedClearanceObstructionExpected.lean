import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-! Literal R2-03 obstruction expectations. No new proof module imported.
The positive row dimension is a diagnostic hypothesis, never an added premise
of M48SelectedIndexSupply. These statements compare the uniform diagonal
certificate's cost, not the optimal local index of the actual rows. -/

noncomputable section
open Real Parameters
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R2S34PlusObstructionExpected

def NearHalf : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D),
    (D.rowDim : ℝ) / 2 ≤ w.n

def SelectedGap : Prop :=
  ∀ (D : Data m48ServedParameters) (w : M48SelectedPrefix D),
    0 < D.rowDim →
    (5 * (D.rowDim : ℝ) * log (1 + D.b^2) * D.budget) * D.logB^39 <
      (w.n : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * log (535919 : ℝ)

def DiagonalCannotMeetCap : Prop :=
  ∀ (D : Data m48ServedParameters) (w : M48SelectedPrefix D),
    0 < D.rowDim →
    ¬ ((w.n : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * log (535919 : ℝ) ≤
      5 * (D.rowDim : ℝ) * log (1 + D.b^2) * D.budget)

end R2S34PlusObstructionExpected

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData

/-!
Pre-edit exact-type regression fixture for S4.04. Transcribed from the declaration
at 35de178dbbca5700ec884f368ec7849075a296fe (blob
ebc0390522fefe03918e964170cdb714a8511442) before the local proof-body edit.
This is a new review fixture, not one of the independently frozen intake fixtures.
-/
noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S4CompletionReviewExpected

def S404 : Prop :=
  ∀ {P : Parameters} (D : Data P) (r : M49TaggedReceipt D),
    DefectHeightWitness D r.prefix.w.basis.n r.completion.k r.prefix.w.basis.y
      (m49PrefixV D r.prefix) (m49PrefixDelta D r.prefix) (D.b^3/4) 0 ∧
    (2*(D.rowDim : ℝ) + r.prefix.w.basis.n)*(D.logB*D.budget) +
      2*m49PrefixDelta D r.prefix + 0 + (r.completion.k : ℝ)*(D.b^3/4-D.mainHeight) ≤
      r.prefix.w.basis.n * (D.logB^2*D.budget)

end Zeta23Arithmetic.Research.Step4Compression.S4CompletionReviewExpected

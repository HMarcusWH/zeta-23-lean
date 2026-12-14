import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion
import Zeta23Arithmetic.Research.Step4Compression.S4Q.ConditionalClosure

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

/-- Explicit sufficient completion version, not a proof of the supplier. -/
theorem rh_of_quotient_completion_supplier_full (h : FullQuotientSupplier) :
    RiemannHypothesis :=
  rh_of_quotient_completion_supplier (quotient_supplier_of_full_receipts h)

end Zeta23Arithmetic.Research.Step4Compression.S4Q

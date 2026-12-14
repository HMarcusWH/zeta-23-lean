import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.ConditionalClosure

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus

/-- Explicit full-completion sufficient version of the aggregate route. -/
theorem rh_of_aggregate_covolume_supplier_full (h : FullAggregateSupplier) :
    RiemannHypothesis :=
  rh_of_aggregate_covolume_supplier (aggregate_supplier_of_full_receipts h)

end Zeta23Arithmetic.Research.Step4Compression.S34Plus

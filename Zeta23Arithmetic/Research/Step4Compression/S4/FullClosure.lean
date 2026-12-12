import Zeta23Arithmetic.Research.Step4Compression.S34.DefectCompletion
import Zeta23Arithmetic.Research.Step4Compression.S4.ConditionalClosure
import Zeta23Arithmetic.Research.Step4Compression.S4.Targets

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S4

/-- The actual full completion and scalar budget remain explicit premises. -/
theorem rh_of_defect_height_supplier_full
    (h : defect_budget_admissible_scales_target) : RiemannHypothesis :=
  rh_of_defect_height_supplier (defect_supplier_of_full_receipts h)

end Zeta23Arithmetic.Research.Step4Compression.S4

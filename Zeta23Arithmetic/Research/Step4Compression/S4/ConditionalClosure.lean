import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Zeta23Arithmetic.Research.Step4Compression.S4

/-- Conditional only at the actual height comparison, with the positive
rank, same short family and index and scale budget as premises. -/
theorem rh_of_defect_height_supplier (h : DefectSupplier) : RiemannHypothesis :=
  rh_of_star_supply (fun P D => star_of_defect_receipt D (h P D))

end Zeta23Arithmetic.Research.Step4Compression.S4

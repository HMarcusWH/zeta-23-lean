import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

/-- Only the downstream conditional comparison. The actual integral
completion and the uniform conjugate determinant bound must be supplied. -/
theorem rh_of_quotient_completion_supplier (h : QuotientSupplier) : RiemannHypothesis :=
  rh_of_star_supply (fun P D => star_of_quotient_receipt D (h P D))

end Zeta23Arithmetic.Research.Step4Compression.S4Q

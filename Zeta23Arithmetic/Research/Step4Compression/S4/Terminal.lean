import Zeta23Arithmetic.Research.Step4Compression.S4.IndependentSupplier

/-! Terminal compositions through the hybrid M48 normalization and M51 selector. -/
open Zeta23.Step4Compression.Weighted
namespace Zeta23Arithmetic.Research.Step4Compression.S4

theorem riemannHypothesis_s4_defect_price : RiemannHypothesis :=
  rh_of_principal_upper_family principal_weighted_upper_via_defect_price

end Zeta23Arithmetic.Research.Step4Compression.S4

import Zeta23.Step4Compression.Weighted.S1.HybridPrimeTolerance

/-! The three registered population targets use one geometric prime estimate
with the M48 finite-place inputs and the M51 polar moments. -/
namespace Zeta23.Step4Compression.Weighted.S1
open Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem countRich_good_supplier : countRich_good_supplier_target :=
  m26_good_supplier_of_tolerance fixed_prime_tolerance_via_m48_hybrid

theorem countRich_good_supplier_null_sequence : countRich_good_supplier_null_sequence_target :=
  m26_null_sequence_of_all_exponents countRich_good_supplier

theorem selected_prime_cofinal_supplier : selected_prime_cofinal_supplier_target :=
  m26_selected_cofinal_of_good countRich_good_supplier

end Zeta23.Step4Compression.Weighted.S1

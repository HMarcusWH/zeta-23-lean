import Zeta23.Step4Compression.Weighted.S1.HybridPrimeTolerance

/-! S2.04 uses a fixed-prime rate obtained with the M48 hybrid prefix and the
M51 polar moments. The chosen prime meets the avoidance condition before its
own eventual pointwise cutoff is obtained. -/
namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem selected_prime_pointwise_supplier : selected_prime_pointwise_supplier_target :=
  m26_selected_pointwise_of_tolerance fixed_prime_tolerance_via_m48_hybrid

end Zeta23.Step4Compression.Weighted.S2

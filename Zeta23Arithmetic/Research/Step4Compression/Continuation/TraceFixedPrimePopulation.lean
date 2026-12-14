import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceAttributedSupply
import Zeta23Arithmetic.Research.Step4Compression.Continuation.SharedCompletionSuppliers
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50Population
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff

/-! Fixed-prime consequences of the finite trace, attributed M24/M48 prefix
normalization and M51 signed selector. The backward height uses the selected
prefix's positive row dimension. Its universal twelve-remainder bound applies
to each rebased datum of the chosen prime, before selecting the final scale. -/

open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem fixed_prime_tolerance_via_trace_attributed_prefix : AllowedToleranceUpper :=
  m26_allowed_tolerance_of_balanced m51_signed_selector_candidate
    (m26_parameter_balanced_of_twelve
      (twelve_remainder_of_tagged_row_pos taggedSupply_via_trace_attributed_prefix))

theorem population_via_trace_attributed_prefix :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target :=
  m50_population_targets fixed_prime_tolerance_via_trace_attributed_prefix

end Zeta23Arithmetic.Research.Step4Compression.Continuation

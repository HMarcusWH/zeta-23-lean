import Zeta23Arithmetic.Research.Step4Compression.Continuation.SharedCompletionSuppliers
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization

/-! The eight selected-family targets on the M48 hybrid scale. The served-prime
and level-prime estimates enter through that normalization. -/
open Zeta23Arithmetic.Research.Step4Compression
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem shared_targets_via_m48_hybrid :
    S4.heightLe_volume_rows_defect_priced_target ∧ S4.defect_budget_admissible_scales_target ∧
    S4Q.data_integral_quotient_completion_target ∧ S4Q.quotient_budget_admissible_scales_target ∧
    S34.data_joint_coverage_quotient_supplier_target ∧ S34.data_joint_coverage_defect_supplier_target ∧
    S34Plus.long_forms_independent_selected_quotient_target ∧ S34Plus.joint_aggregate_supply_target :=
  shared_targets_of_tagged_supply m50_tagged_supply_of_m48_hybrid

end Zeta23Arithmetic.Research.Step4Compression.Continuation

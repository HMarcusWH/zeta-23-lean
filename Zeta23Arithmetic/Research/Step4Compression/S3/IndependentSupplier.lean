import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48RetainedShort
import Zeta23Arithmetic.Research.Step4Compression.S3.DirectFamilyTarget

/-! Direct S3 replaces the enough-forms step through the M47 trace on
the actual projected Poincaré maps. M48 retains the permitted short-form
normalization from Alpöge / Claude / Anthropic. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem enough_forms_via_projected_coverage_direct :
    enough_forms_via_projected_coverage_direct_target :=
  m47_direct_enough_supplier_candidate

theorem exists_family_covolumeSq_le_via_projected_coverage_direct :
    exists_family_covolumeSq_le_via_projected_coverage_direct_target := by
  intro P D
  exact m48_exact_short_of_enough_normalization D
    (m48_retained_normalization_candidate D) (enough_forms_via_projected_coverage_direct D)

end Zeta23Arithmetic.Research.Step4Compression.S3

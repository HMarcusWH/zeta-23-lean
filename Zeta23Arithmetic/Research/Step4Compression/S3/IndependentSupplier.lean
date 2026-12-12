import Zeta23Arithmetic.Research.Step4Compression.S3.SourceMatch
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43IsotypicJoin
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCoverage
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47DirectSpectral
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

theorem data_rowdim_pos_independent : data_rowdim_pos_independent_target :=
  fun D => D.m47_actual_positive_row_candidate

theorem data_projected_orbit_coverage : data_projected_orbit_coverage_target :=
  m47_direct_spectral_supplier_candidate

theorem data_projected_orbit_coverage_isotypic : data_projected_orbit_coverage_isotypic_target :=
  Data.m43_isotypic_supplier_candidate

theorem enough_forms_via_projected_coverage : enough_forms_via_projected_coverage_direct_target :=
  fun D => S34.exact_enough_of_source_spectral_coverage _ D (data_projected_orbit_coverage _ D)

theorem enough_forms_via_projected_coverage_isotypic :
    enough_forms_via_projected_coverage_direct_target :=
  fun D => S34.exact_enough_of_source_spectral_coverage _ D
    (spectral_coverage_of_isotypic D (data_projected_orbit_coverage_isotypic _ D))

/-- The two spectral short-family deductions retain the original S3-permitted
short normalization. Each takes its own spectral coverage witness. -/
theorem exists_family_covolumeSq_le_via_projected_coverage :
    exists_family_covolumeSq_le_via_projected_coverage_direct_target :=
  fun D => m48_exact_short_of_enough_normalization D (m48_retained_normalization_candidate D)
    (enough_forms_via_projected_coverage D)

theorem exists_family_covolumeSq_le_via_projected_coverage_isotypic :
    exists_family_covolumeSq_le_via_projected_coverage_direct_target :=
  fun D => m48_exact_short_of_enough_normalization D (m48_retained_normalization_candidate D)
    (enough_forms_via_projected_coverage_isotypic D)

end Zeta23Arithmetic.Research.Step4Compression.S3

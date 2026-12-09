import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers
import Zeta23Arithmetic.Research.Step4Compression.S3.IndependentSupplier
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos

namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- The M47 row bound pays for both the main comparison and the nonzero
kernel scalars in the long-form argument on the same arithmetic datum. -/
theorem riemannHypothesis_s3_projected_coverage_direct : RiemannHypothesis := by
  apply rh_of_star_supply
  intro P D
  have hrow := (enough_forms_via_projected_coverage_direct D).2.1
  exact star_of_exact_covolume P D hrow
    (exists_family_covolumeSq_le_via_projected_coverage_direct D)
    (fun n y δ V hi hb hI hV =>
      Data.s3_integral_forms_long_of_row_pos (D := D) hrow hi hb hI hV)

theorem riemannHypothesis_s3_projected_coverage : RiemannHypothesis := by
  apply rh_of_star_supply
  intro P D
  have hrow := (enough_forms_via_projected_coverage D).2.1
  exact star_of_exact_covolume P D hrow (exists_family_covolumeSq_le_via_projected_coverage D)
    (fun n y δ V hi hb hI hV => Data.s3_integral_forms_long_of_row_pos (D := D) hrow hi hb hI hV)

theorem riemannHypothesis_s3_projected_coverage_isotypic : RiemannHypothesis := by
  apply rh_of_star_supply
  intro P D
  have hrow := (enough_forms_via_projected_coverage_isotypic D).2.1
  exact star_of_exact_covolume P D hrow
    (exists_family_covolumeSq_le_via_projected_coverage_isotypic D)
    (fun n y δ V hi hb hI hV => Data.s3_integral_forms_long_of_row_pos (D := D) hrow hi hb hI hV)

end Zeta23Arithmetic.Research.Step4Compression.S3

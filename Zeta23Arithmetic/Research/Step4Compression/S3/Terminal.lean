import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers
import Zeta23Arithmetic.Research.Step4Compression.S3.IndependentSupplier

namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Narrow direct-enough route. The same datum supplies the new positive
row dimension and the reconstructed family. The retained long-form bound,
coarse estimate and signed selector are those of the S3 conditional route. -/
theorem riemannHypothesis_s3_projected_coverage_direct : RiemannHypothesis := by
  apply rh_of_star_supply
  intro P D
  exact star_of_exact_covolume P D (enough_forms_via_projected_coverage_direct D).2.1
    (exists_family_covolumeSq_le_via_projected_coverage_direct D)
    (fun n y δ V hi hb hI hV => D.integral_forms_long hi hb hI hV)

end Zeta23Arithmetic.Research.Step4Compression.S3

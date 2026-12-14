import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Zeta23Arithmetic.Research.Step4Compression.S3

/-- Narrow route retaining short_forms, integral_forms_long, the old coarse
bound and second-scale selector. The new exact enough premise is exposed. -/
theorem rh_of_projected_coverage_supplier_of_enough
    (h : ∀ (P : Parameters) (D : Data P), ExactEnough D) : RiemannHypothesis := by
  apply rh_of_star_supply
  intro P D
  exact star_of_exact_covolume P D (h P D).2.1 (short_family_of_enough P D (h P D))
    (fun n y δ V hi hb hI hV => D.integral_forms_long hi hb hI hV)

end Zeta23Arithmetic.Research.Step4Compression.S3

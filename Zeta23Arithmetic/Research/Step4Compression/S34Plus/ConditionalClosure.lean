import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus

theorem rh_of_exact_joint_covolume_supplier (h : ExactCovolumeSupplier) :
    RiemannHypothesis := by
  apply rh_of_star_supply
  intro P D
  obtain ⟨hrow,hs,hl⟩ := h P D
  exact star_of_exact_covolume P D hrow hs hl

/-- Conditional height-certificate receiver. Constructing the actual
common quotient/integrality supplier is still open. -/
theorem rh_of_aggregate_covolume_supplier (h : AggregateSupplier) :
    RiemannHypothesis :=
  rh_of_star_supply (fun P D => star_of_aggregate_receipt D (h P D))

end Zeta23Arithmetic.Research.Step4Compression.S34Plus

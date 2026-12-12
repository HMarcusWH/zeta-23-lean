import Zeta23.Step4Compression.Weighted.S2.IndependentSupplier
import Zeta23.Step4Compression.Weighted.S2.SelectedPrimeLandau

/-! Apply the selected-prime Landau argument to the hybrid geometric rate.
This composition inherits the same prime-error input as the S1 terminals. -/
namespace Zeta23.Step4Compression.Weighted.S2

theorem riemannHypothesis_s2_selected_prime_pointwise : RiemannHypothesis :=
  rh_of_selected_prime_pointwise_supplier selected_prime_pointwise_supplier

end Zeta23.Step4Compression.Weighted.S2

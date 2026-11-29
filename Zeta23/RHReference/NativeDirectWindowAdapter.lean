import Zeta23.RHReference.CofinalEnergyClosure
import Zeta23.RHReference.NativeDirect.WindowSupply

set_option autoImplicit false

namespace Zeta23.RHReference

/-- Proof II. The native literal windows feed the C1 and generated-pair consumer. -/
theorem riemannHypothesis_native_direct_windows : RiemannHypothesis :=
  riemannHypothesis_of_direct_windows NativeDirect.native_literal_windows

end Zeta23.RHReference

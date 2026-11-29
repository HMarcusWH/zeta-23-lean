import Zeta23.RHReference.DirectDisplacementClosure
import Zeta23.RHReference.NativeDirect.WindowSupply

set_option autoImplicit false

namespace Zeta23.RHReference

/-- Proof III. The same literal windows feed the quantitative displacement consumer. -/
theorem riemannHypothesis_native_direct_displacement : RiemannHypothesis :=
  riemannHypothesis_of_direct_windows_via_displacement NativeDirect.native_literal_windows

end Zeta23.RHReference

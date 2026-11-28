import Zeta23.RHReference.DirectDisplacementClosure
import Zeta23.RHReference.DirectWindowSource

/-!
# Original arithmetic windows and the direct displacement consumer

The same original complete-window supplier feeds a second terminal consumer.
Verification of the full supplier, common terminal, and fresh exported proof is
recorded separately in `verification/direct-displacement`.
-/

namespace Zeta23.RHReference

/-- The original literal windows composed with direct displacement closure. -/
theorem riemannHypothesis_direct_displacement : RiemannHypothesis :=
  riemannHypothesis_of_direct_windows_via_displacement principal_literal_windows

end Zeta23.RHReference

#print axioms Zeta23.RHReference.riemannHypothesis_direct_displacement

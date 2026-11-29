import Zeta23.RHReference.CompactWindowSource
import Zeta23.RHReference.CofinalEnergyClosure

/-!
# Compact/Perron windows and the native generated-pair consumer

The supplier is the checked compact arithmetic followed by fixed-strip Perron
transfer. The consumer preserves the original native cutoff, complete energy
window, C1 contract and actual generated trial pair.
-/

set_option autoImplicit false

namespace Zeta23.RHReference

/-- Exact stock RH target through the compact/Perron window supplier and the
cofinal native spectral consumer. -/
theorem riemannHypothesis_compact_windows : RiemannHypothesis :=
  riemannHypothesis_of_direct_windows compact_literal_windows

end Zeta23.RHReference

#print axioms Zeta23.RHReference.riemannHypothesis_compact_windows

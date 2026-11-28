import Zeta23.RHReference.CompactWindowSource
import Zeta23.RHReference.DirectDisplacementClosure

/-!
# Compact/Perron windows and the direct displacement consumer

The same compact supplier feeds the quantitative displacement closure. This
ending does not use the C1/generated-pair terminal chain. It retains the
supplier's preceding fixed-strip zero exclusion and Perron transfer.
-/

set_option autoImplicit false

namespace Zeta23.RHReference

/-- Exact stock RH target through compact/Perron windows and displacement. -/
theorem riemannHypothesis_compact_displacement : RiemannHypothesis :=
  riemannHypothesis_of_direct_windows_via_displacement compact_literal_windows

end Zeta23.RHReference

#print axioms Zeta23.RHReference.riemannHypothesis_compact_displacement

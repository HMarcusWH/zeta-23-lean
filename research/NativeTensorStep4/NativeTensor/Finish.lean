import NativeTensor.C1

/-! The only new RH endpoint. It consumes the independently compiled C1 supplier. -/

namespace Zeta23.NativeTensor

theorem throughGeneratedPair : _root_.RiemannHypothesis :=
  Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair nativeC1

end Zeta23.NativeTensor
#print axioms Zeta23.NativeTensor.throughGeneratedPair

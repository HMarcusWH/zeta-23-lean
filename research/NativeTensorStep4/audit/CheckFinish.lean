import NativeTensor.Finish
import Audit

example : _root_.RiemannHypothesis := Zeta23.NativeTensor.throughGeneratedPair

set_option maxHeartbeats 0 in
run_cmd do
  NativeTensorAudit.audit ``Zeta23.NativeTensor.throughGeneratedPair `NativeTensor.Finish
    [``Zeta23.NativeTensor.nativeC1,
     ``Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair,
     ``Zeta23.RHReference.generated_pair_excludes_c1,
     ``Zeta23.RHReference.generated_pair_eventually_refutes_slice_bounds,
     ``Zeta23.ExceptionalZero.exists_generatedStep123CompleteOutput] true

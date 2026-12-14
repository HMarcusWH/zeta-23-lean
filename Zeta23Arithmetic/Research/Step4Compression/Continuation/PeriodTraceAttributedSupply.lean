import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceWitness
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48AttributedShort

/-! Common-period supply using the attributed M24/M48 normalization for
the chosen prefix. The finite-trace calculation is in PeriodTraceWitness.
The independent short-normalization requirement remains open. -/

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem taggedSupply_via_trace_attributed_prefix : M50TaggedSupply :=
  taggedSupply_iff_strong_prefix_via_trace.mpr
    (fun _ D => m48_attributed_strong_prefix_candidate D)

end Zeta23Arithmetic.Research.Step4Compression.Continuation

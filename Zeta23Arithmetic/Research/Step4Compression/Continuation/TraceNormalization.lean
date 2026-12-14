import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceWitness
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ActualPrefix

/-! Identify the arithmetic left in the shared-prefix supply after the
period trace and the M47 row selection. M48Normalization names one rational
scale and one spanning set before all finite and ordinary place tests. -/

open Parameters
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem taggedSupply_iff_normalization_via_trace :
    M50TaggedSupply ↔ ∀ (P : Parameters) (D : Data P), Nonempty (M48Normalization D) := by
  constructor
  · intro supply P D
    obtain ⟨r⟩ := supply P D
    exact ⟨r.prefix.w.normalization⟩
  · intro normalizations
    exact taggedSupply_iff_strong_prefix_via_trace.mpr
      (fun P D => m48_strong_prefix_of_normalization D (normalizations P D))

end Zeta23Arithmetic.Research.Step4Compression.Continuation

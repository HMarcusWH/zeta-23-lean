import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48M25BridgeDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22DefectCompletionCandidate

/-! The selected prefix stays fixed in the quotient completion statement. -/
open Parameters
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace Step4PR333Expected.M48FixedPrefixBridge

def StrongShort : Prop :=
  ∀ {P : Parameters} (D : Data P), M48StrongPrefix D → StrongShortFamily D

def CommonQuotient : Prop :=
  ∀ {P : Parameters} (D : Data P) (p : M48StrongPrefix D), PeriodGeneratorSpan D →
    ∃ (k : ℕ) (Q g : ℝ), D.rowDim = p.w.basis.n + k ∧
      FullQuotientCompletion D p.w.basis.n k p.w.basis.y
        (m48PrefixV D p) (m48PrefixDelta D p) Q g ∧
      Q + (k : ℝ) * g ≤ (k : ℝ) * (D.b ^ 3 / 4)

end Step4PR333Expected.M48FixedPrefixBridge

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48M25BridgeDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CommonCompletion

/-! Conditional bridge, using the literal fixed selected prefix.
The period-generator span and arithmetic completion remain unqualified.
No independent choice of y, index bound or uniform volume is made. -/
noncomputable section
open Finset Module Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- Projection to the unchanged M25 interface; used set, rank, same y. -/
theorem m48_strong_short_of_prefix (D : Data P) (p : M48StrongPrefix D) : StrongShortFamily D := by
  refine ⟨p.w.basis.used,p.w.basis.n,p.w.basis.y,p.w.basis.row_independent,p.w.used_dim,
    ?_,p.strong_cost,p.strong_rank,p.w.index,p.w.covolume⟩
  intro j
  rw [← p.w.used_span]
  exact subset_span ⟨j,rfl⟩

/-- This conclusion names the same y *inside* the full quotient receipt.
No existential erasure and reselection of a prefix at this handoff. -/
theorem m48_common_quotient_of_fixed_prefix (D : Data P) (p : M48StrongPrefix D)
    (hgen : PeriodGeneratorSpan D) :
    ∃ (k : ℕ) (Q g : ℝ), D.rowDim = p.w.basis.n+k ∧
      FullQuotientCompletion D p.w.basis.n k p.w.basis.y
        (m48PrefixV D p) (m48PrefixDelta D p) Q g ∧
      Q+(k:ℝ)*g ≤ (k:ℝ)*(D.b^3/4) :=
  m25_common_quotient_of_period_generators P D p.w.basis.n p.w.basis.y
    (m48PrefixV D p) (m48PrefixDelta D p) hgen p.w.basis.row_independent
    p.w.index p.w.covolume

end Zeta23Arithmetic.Research.Step4Compression.Continuation

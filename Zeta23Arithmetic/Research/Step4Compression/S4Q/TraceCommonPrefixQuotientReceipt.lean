import Zeta23Arithmetic.Research.Step4Compression.S4Q.CommonPrefixQuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceWitness

/-!
Retained-foundation instantiation of the common-prefix receipt.

The common relative period is supplied by trace_common_period. Its
grid-surjection, grid-period climb, short-grid span, dual tests and local
trace invariant remain actual dependencies. This file does not establish
an independent short normalization, Q08 budget supplier or RH admission.
Pinned source replay is pending.
-/

noncomputable section
open Real Module Parameters
open LevelPlaces.LevelForm

namespace Zeta23Arithmetic.Research.Step4Compression.S4Q
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- One period and one fitted family, hence one gamma, are fixed before
every independent prefix and its actual index/covolume receipts. -/
theorem trace_common_prefix_quotient_receipts
    {P : Parameters} (D : Data P) :
    ∃ (c : D.MFoldTwist → ℂˣ)
      (θ : PrimePadicIso → D.MFoldTwist),
      D.CostsSquares (2 * D.m * D.m) (c ·) ∧
      D.IsFitFamily θ ∧
      ∀ {n : ℕ} (y : Fin n → D.rows) (V δ : ℝ),
        LinearIndependent ℂ y → D.IndexLe y δ →
        (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
        Nonempty
          (CommonPrefixQuotientReceipt D c θ n y V δ) := by
  obtain ⟨c, hc, hspan⟩ := trace_common_period D
  obtain ⟨θ, hfit, hcompletion⟩ :=
    common_prefix_receipts_of_relative_spans D c hc hspan
  exact ⟨c, θ, hc, hfit, hcompletion⟩

end Zeta23Arithmetic.Research.Step4Compression.S4Q

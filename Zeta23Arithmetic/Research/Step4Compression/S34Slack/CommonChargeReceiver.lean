import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.AggregateCovolume

/-!
R3-05 follow-up: expose the exact receiving interface for any independently
justified physical index price on one actual arithmetic family.

This is an interface adapter, not new affordability mathematics. It retains
one D, y, V, δ, J, Q, g and one FullQuotientCompletion. In particular a cheaper
IndexLe price does not silently reprice an old completion: the caller supplies
the completion at that same δ. J already includes the charged index via the
literal short-height comparison, so 2δ is not charged a second time in J*.

The full quotient-height receiver and paired cancellation retain their
Alpöge / Claude / Anthropic arithmetic origins, lsernau/grh-lean at
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. No Gamma or retained
selector is selected here. The original relaxed supplier and both conditional
selector alternatives remain unchanged. Candidate source, uncompiled.
-/
noncomputable section
open Real Parameters Module
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- Keep the same physical family and completion through the local price,
charged ordinary bound, paired lower bound and full power allowance. -/
theorem relaxed_aggregate_and_two_sided_of_common_charge
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ J Q g σ : ℝ)
    (hn : 0 < n) (hdim : n + k = D.rowDim)
    (hi : LinearIndependent ℂ y) (hI : D.IndexLe y δ)
    (hshort : V + 2 * δ ≤ (n : ℝ) *
      (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + J)
    (hfull : FullQuotientCompletion D n k y V δ Q g)
    (hbudget : (2 * (D.rowDim : ℝ) + (n : ℝ)) * (D.logB * D.budget) + J + Q +
      (k : ℝ) * g - (k : ℝ) * D.mainHeight ≤
        (n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ)) :
    RelaxedAggregateReceipt D σ ∧
      (n : ℝ) * (D.m * D.remainder) ≤
        (2 * (D.rowDim : ℝ) + (n : ℝ)) * (D.logB * D.budget) + J + Q +
          (k : ℝ) * g - (k : ℝ) * D.mainHeight ∧
      (2 * (D.rowDim : ℝ) + (n : ℝ)) * (D.logB * D.budget) + J + Q +
        (k : ℝ) * g - (k : ℝ) * D.mainHeight ≤
          (n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ) := by
  refine ⟨⟨n, k, y, V, δ, J, Q, g, hn, hdim, hi, hI, hshort, hfull, hbudget⟩,
    ?_, hbudget⟩
  have hdim' : (n : ℝ) + (k : ℝ) = D.rowDim := by exact_mod_cast hdim
  have hlow := lower_of_height_receipt D V δ (Q + (k : ℝ) * g)
    (full_quotient_height_receipt P D n k y V δ Q g hfull)
  have hpaired : (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤
      V + 2 * δ + Q + (k : ℝ) * g := by
    linarith only [hlow]
  exact S34Plus.aggregate_covolume_budget_cancel n D.rowDim k D.mainHeight
    (D.logB * D.budget) V δ Q g J (D.m * D.remainder) hdim' hshort hpaired

end Zeta23Arithmetic.Research.Step4Compression.S34Slack

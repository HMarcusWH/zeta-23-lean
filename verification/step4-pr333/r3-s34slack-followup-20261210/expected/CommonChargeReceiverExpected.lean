import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions

/-! Independent literal expectation for the receiving interface. Authored
before the candidate. Every receipt and every scalar uses one D and one y.
No affordability, local matrix, completion, selector, or supplier is asserted. -/
noncomputable section
open Real Parameters Module
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace R3S34SlackFollowupExpected

abbrev CommonChargeReceiver : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ J Q g σ : ℝ),
    0 < n → n + k = D.rowDim → LinearIndependent ℂ y → D.IndexLe y δ →
    V + 2 * δ ≤ (n : ℝ) *
      (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + J →
    FullQuotientCompletion D n k y V δ Q g →
    (2 * (D.rowDim : ℝ) + (n : ℝ)) * (D.logB * D.budget) + J + Q +
      (k : ℝ) * g - (k : ℝ) * D.mainHeight ≤
        (n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ) →
    RelaxedAggregateReceipt D σ ∧
      (n : ℝ) * (D.m * D.remainder) ≤
        (2 * (D.rowDim : ℝ) + (n : ℝ)) * (D.logB * D.budget) + J + Q +
          (k : ℝ) * g - (k : ℝ) * D.mainHeight ∧
      (2 * (D.rowDim : ℝ) + (n : ℝ)) * (D.logB * D.budget) + J + Q +
        (k : ℝ) * g - (k : ℝ) * D.mainHeight ≤
          (n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ)

end R3S34SlackFollowupExpected

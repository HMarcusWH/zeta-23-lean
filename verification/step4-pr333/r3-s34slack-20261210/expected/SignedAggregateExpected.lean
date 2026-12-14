import Zeta23Arithmetic.Research.Step4Compression.S34Slack.ActualClearanceObstruction
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightScale

/-! Independent literal expectations, written before the R3 candidate body.
These statements concern the actual selected prefix and one fixed completion.
They do not construct an independent supplier or lower-bound an optimal index. -/
noncomputable section
open Real Filter Parameters
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace R3S34SlackSignedAggregateExpected

abbrev SelectedSignedOverhead : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D) {V δ : ℝ}
    (z : M49FixedCompletion D w.n w.y V δ),
    -(7 / 3 : ℝ) * (w.n : ℝ) * (D.logB * D.budget) ≤
      (2 * (D.rowDim : ℝ) + (w.n : ℝ)) * (D.logB * D.budget) +
        m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight

abbrev ServedSignedPivotBound : Prop :=
  ∀ (D : Data m48ServedParameters) (w : M48SelectedPrefix D) {V δ : ℝ}
    (z : M49FixedCompletion D w.n w.y V δ) (J S : ℝ) (r : ℕ),
    1 ≤ S →
    (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) ≤ J →
    (2 * (D.rowDim : ℝ) + (w.n : ℝ)) * (D.logB * D.budget) + J +
      m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight ≤
        (w.n : ℝ) * (D.logB ^ 2 * D.budget * S) →
    (D.m : ℝ) * (r : ℝ) ≤
      4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.logB ^ 5 * S

abbrev ServedSignedPivotDensity : Prop :=
  ∀ (D : Data m48ServedParameters) (w : M48SelectedPrefix D) {V δ : ℝ}
    (z : M49FixedCompletion D w.n w.y V δ) (ε σ J : ℝ) (r : ℕ),
    0 ≤ σ → D.logB = D.x ^ ε →
    (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) ≤ J →
    (2 * (D.rowDim : ℝ) + (w.n : ℝ)) * (D.logB * D.budget) + J +
      m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight ≤
        (w.n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ) →
    (r : ℝ) ≤
      4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.x ^ (5 * ε + σ - 1 / 2)

abbrev EventualNoSelectedUniformSignedAggregate : Prop :=
  ∀ (η ε σ : ℝ), 0 < ε → ε < 1 / 100 → 0 ≤ σ → η ≤ 1 / 2 →
    6 * ε + σ < η →
    ∀ᶠ x : ℝ in atTop, ∀ (D : Data m48ServedParameters),
      D.x = x → D.logB = x ^ ε → ∀ (u : ℝ) (hv : ValidRebase D u)
      (w : M48SelectedPrefix (rebase D u hv)) {V δ : ℝ}
      (z : M49FixedCompletion (rebase D u hv) w.n w.y V δ) (J : ℝ),
      0 < w.n →
      (w.n : ℝ) * ((rebase D u hv).m48ProjectedClearance 535919 : ℝ) *
        Real.log (535919 : ℝ) ≤ J →
      ¬ ((2 * ((rebase D u hv).rowDim : ℝ) + (w.n : ℝ)) *
            ((rebase D u hv).logB * (rebase D u hv).budget) + J +
          m49Q (rebase D u hv) z.k + (z.k : ℝ) * m49G (rebase D u hv) -
            (z.k : ℝ) * (rebase D u hv).mainHeight ≤
          (w.n : ℝ) * ((rebase D u hv).logB ^ 2 * (rebase D u hv).budget * x ^ σ))

end R3S34SlackSignedAggregateExpected

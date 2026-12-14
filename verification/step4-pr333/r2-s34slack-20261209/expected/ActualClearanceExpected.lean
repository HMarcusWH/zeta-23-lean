import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions

/-! Independent literal expectations frozen before the candidate proof source.
They describe the cost of the displayed uniform clearing matrix only; they
do not lower-bound the optimal index of the actual selected rows. -/
noncomputable section
open Real Filter Parameters
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R2S34SlackActualClearanceExpected

def ScaledLower : Prop :=
  ∀ D : Data m48ServedParameters,
    (D.m : ℝ) * D.budget ≤
      (18480 * 535919 : ℝ) * D.logB ^ 3 *
        ((D.m48ProjectedClearance 535919 : ℝ) + D.budget)

def FinitePowerObstruction : Prop :=
  ∀ (D : Data m48ServedParameters) (S : ℝ), 1 ≤ S →
    2 * (18480 * 535919 : ℝ) * D.logB ^ 5 * S < (D.m : ℝ) →
    D.logB ^ 2 * D.budget * S < (D.m48ProjectedClearance 535919 : ℝ)

def EventualPowerObstruction : Prop :=
  ∀ ε σ : ℝ, 0 < ε → 0 ≤ σ → 5 * ε + σ < 1 / 2 →
    ∀ᶠ x : ℝ in atTop, ∀ D : Data m48ServedParameters,
      D.x = x → D.logB = x ^ ε →
      D.logB ^ 2 * D.budget * x ^ σ < (D.m48ProjectedClearance 535919 : ℝ)

def RebasedUniformPriceObstruction : Prop :=
  ∀ η ε σ : ℝ, 0 < ε → ε < 1 / 100 → 0 ≤ σ →
    η ≤ 1 / 2 → 6 * ε + σ < η →
    ∀ᶠ x : ℝ in atTop, ∀ (D : Data m48ServedParameters),
      D.x = x → D.logB = x ^ ε → ∀ (u : ℝ) (hv : ValidRebase D u)
      (n : ℕ), 0 < n →
      (n : ℝ) * ((rebase D u hv).logB ^ 2 * (rebase D u hv).budget * x ^ σ) <
        (n : ℝ) * ((rebase D u hv).m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ)

def NoNonnegativeAllocation : Prop :=
  ∀ η ε σ : ℝ, 0 < ε → ε < 1 / 100 → 0 ≤ σ →
    η ≤ 1 / 2 → 6 * ε + σ < η →
    ∀ᶠ x : ℝ in atTop, ∀ (D : Data m48ServedParameters),
      D.x = x → D.logB = x ^ ε → ∀ (u : ℝ) (hv : ValidRebase D u)
      (n : ℕ), 0 < n → ∀ R : ℝ, 0 ≤ R →
      ¬ ((n : ℝ) * ((rebase D u hv).m48ProjectedClearance 535919 : ℝ) *
          Real.log (535919 : ℝ) + R ≤
        (n : ℝ) * ((rebase D u hv).logB ^ 2 * (rebase D u hv).budget * x ^ σ))

end R2S34SlackActualClearanceExpected

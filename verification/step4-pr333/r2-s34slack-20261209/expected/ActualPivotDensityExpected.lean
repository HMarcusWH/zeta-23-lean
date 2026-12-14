import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-! Literal density obligations frozen before candidate proofs. The rank r
counts pivots priced at the displayed universal exponent. These propositions
say nothing about optimal local invariant factors or cheaper pivot exponents.
Natural n and r include zero, so the zero-rank boundary remains literal. -/
noncomputable section
open Real Parameters
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R2S34SlackActualPivotDensityExpected

def ScaleAbsorption : Prop :=
  ∀ D : Data m48ServedParameters,
    2 * (18480 * 535919 : ℝ) * D.logB ^ 3 ≤ (D.m : ℝ)

def FinitePivotBudget : Prop :=
  ∀ (D : Data m48ServedParameters) (S : ℝ) (n r : ℕ),
    (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) ≤
        (n : ℝ) * (D.logB ^ 2 * D.budget * S) →
    (D.m : ℝ) * (r : ℝ) ≤
      2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.logB ^ 5 * S

def ActualPowerPivotDensity : Prop :=
  ∀ (D : Data m48ServedParameters) (ε σ : ℝ),
    D.logB = D.x ^ ε → ∀ n r : ℕ,
    (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) ≤
        (n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ) →
    (r : ℝ) ≤
      2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.x ^ (5 * ε + σ - 1 / 2)

end R2S34SlackActualPivotDensityExpected

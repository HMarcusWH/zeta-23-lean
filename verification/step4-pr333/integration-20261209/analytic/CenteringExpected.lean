import Mathlib

/-! Supplemental literal expectations for the centering extraction.
These definitions import no project source. They are authored during central
integration, after the candidate, and are not represented as a historical freeze.
The original GWIN fixtures are unchanged. -/
noncomputable section
open Real Set Filter MeasureTheory

namespace Step4IntegrationAnalyticExpected

def OppositeSamples : Prop :=
  ∀ {v w z ε δ : ℝ}, w ≤ ε → -z ≤ ε →
    |w - v| ≤ δ → |z - v| ≤ δ → |v| ≤ ε + δ

def DiagonalOscillation : Prop :=
  ∀ {R : ℝ → ℝ},
    (∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp T),
      ∃ u ∈ Icc T (T ^ 2), R (exp u) - A * R (exp u) ≤ exp (-T)) →
    (∀ᶠ v : ℝ in atTop, ∀ w ≥ v,
      |R (exp w) - R (exp v)| ≤ exp (-v ^ (11/20 : ℝ))) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in atTop,
      |R (exp u)| ≤ exp (-c * u ^ (11/20 : ℝ))

def CenteredCountWindow : Prop :=
  ∀ (a : ℕ → ℝ) (density c : ℝ) (R : ℝ → ℝ),
    (∀ᶠ x : ℝ in atTop,
      |(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) - density * x| ≤
        x * exp (-(log x) ^ (11/20 : ℝ)) / (log x) ^ 2) →
    (∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp T),
      ∃ u ∈ Icc T (T ^ 2), R (exp u) - A * R (exp u) ≤ exp (-T)) →
    (∀ x : ℝ, 1 ≤ x → R x =
      (∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) / t ^ 2)
        - density * log x - c) →
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ u in atTop,
      |R (exp u)| ≤ exp (-rate * u ^ (11/20 : ℝ))

end Step4IntegrationAnalyticExpected

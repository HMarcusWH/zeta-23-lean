import Zeta23.Step4Compression.Analytic.GWIN.FixedConductorCentering

noncomputable section
open Real Set Filter MeasureTheory
open Zeta23.Step4Compression.Analytic.GWIN

-- Independent literal statement checks: no candidate-defined expected RHS.
example {v w z ε δ : ℝ} (upper : w ≤ ε) (lower : -z ≤ ε)
    (hw : |w - v| ≤ δ) (hz : |z - v| ≤ δ) : |v| ≤ ε + δ :=
  abs_le_of_opposite_diagonal_samples upper lower hw hz

example {R : ℝ → ℝ}
    (win : ∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp T),
      ∃ u ∈ Icc T (T ^ 2), R (exp u) - A * R (exp u) ≤ exp (-T))
    (osc : ∀ᶠ v : ℝ in atTop, ∀ w ≥ v,
      |R (exp w) - R (exp v)| ≤ exp (-v ^ (11/20 : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in atTop,
      |R (exp u)| ≤ exp (-c * u ^ (11/20 : ℝ)) :=
  stretched_tail_of_diagonal_oscillation win osc

example (a : ℕ → ℝ) (density c : ℝ) (R : ℝ → ℝ)
    (count : ∀ᶠ x : ℝ in atTop,
      |(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) - density * x| ≤
        x * exp (-(log x) ^ (11/20 : ℝ)) / (log x) ^ 2)
    (win : ∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp T),
      ∃ u ∈ Icc T (T ^ 2), R (exp u) - A * R (exp u) ≤ exp (-T))
    (centering : ∀ x : ℝ, 1 ≤ x → R x =
      (∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) / t ^ 2)
        - density * log x - c) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ u in atTop,
      |R (exp u)| ≤ exp (-rate * u ^ (11/20 : ℝ)) :=
  stretched_tail_of_count_and_diagonal_window a density c R count win centering

-- Both upper samples can be negative: a second upper bound cannot replace
-- the opposite signed sample, even with zero oscillation.
example : ((-1 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 0 ∧
    |(-1 : ℝ) - (-1)| ≤ 0) ∧ ¬ |(-1 : ℝ)| ≤ 0 := by
  norm_num

#print axioms Zeta23.Step4Compression.Analytic.GWIN.abs_le_of_opposite_diagonal_samples
#print axioms Zeta23.Step4Compression.Analytic.GWIN.stretched_tail_of_diagonal_oscillation
#print axioms Zeta23.Step4Compression.Analytic.GWIN.stretched_tail_of_count_and_diagonal_window

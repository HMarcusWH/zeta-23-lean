import Zeta23.Step4Compression.Analytic.GWIN.M51LinearWindow
import Zeta23Arithmetic.New.Endgame.OneSidedCriterion

/-!
Uses the retained IsPolar.eventually_moment_le source of Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. Does not call the old signed-window theorem or GWIN.06.
The retained moment theorem and actual IsPolar source remain dependencies.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.GWIN

/-- Freeze one moment radius and one constant for both functions and every k. -/
theorem m51_fixed_polar_moments (E E' : ℝ → ℝ) (r r' : ℂ → ℂ)
    (h : IsPolar E r) (h' : IsPolar E' r') :
    ∃ R B : ℝ, 3 < R ∧ R < 4 ∧ 1 ≤ B ∧
      M51FixedMoments E R B ∧ M51FixedMoments E' R B := by
  obtain ⟨R, c, d, p, q⟩ :=
    (h.eventually_moment_le.and
      (h'.eventually_moment_le.and (Ioo_mem_nhdsGT (show (3 : ℝ) < 4 by norm_num)))).exists
  obtain ⟨B, hE, hE', hB⟩ := (c.and (d.and (eventually_ge_atTop (1 : ℝ)))).exists
  exact ⟨R, B, p, q, hB, hE, hE'⟩

/-- Actual generic polar theorem; C depends on the fixed pair and exponents. -/
theorem m51_linear_window_of_polar (E E' : ℝ → ℝ) (r r' : ℂ → ℂ)
    (h : IsPolar E r) (h' : IsPolar E' r') (α τ : ℝ) (hα : 0 ≤ α) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ X ∈ Icc 0 (exp (α * T)),
      ∃ u ∈ Icc T (C * T), E u - X * E' u ≤ exp (-τ * T) := by
  obtain ⟨R, B, hR, _, hB, hE, hE'⟩ := m51_fixed_polar_moments E E' r r' h h'
  exact m51_linear_window_of_fixed E E' R B α τ hR hB hα hτ hE hE'

/-- Literal GWIN.06 proposition with a different proof and linear-order
moments. Kept additive, because frozen GWIN.03--05 require other budgets. -/
theorem m51_original_signed_window (E E' : ℝ → ℝ) (r r' : ℂ → ℂ)
    (h : IsPolar E r) (h' : IsPolar E' r') :
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Icc 0 t.exp,
      ∃ u ∈ Icc t (t ^ 2), E u - X * E' u ≤ (-t).exp := by
  obtain ⟨C, _, hc⟩ := m51_linear_window_of_polar E E' r r' h h' 1 1 (by norm_num) (by norm_num)
  simpa only [one_mul, neg_mul, neg_one_mul] using m51_quadratic_of_linear E E' 1 1 C hc

end Zeta23.Step4Compression.Analytic.GWIN

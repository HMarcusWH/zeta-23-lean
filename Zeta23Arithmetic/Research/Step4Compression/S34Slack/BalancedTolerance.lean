import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets

/-! Tolerance extension for the actual same-prime balanced-window target.

Increasing s preserves the very same prime, amplitude C, complete first-scale
windows and coefficients A_x. In particular, proving the frozen population
target on 0 < s < 3/8 suffices for all s > 0. No tail estimate, selector,
arithmetic supplier or terminal theorem is used in this reduction.

Independent literal expectations were committed before this proof file in
7fb6061fac64ff7d1b0a2e057c037675be43159f.
-/
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
noncomputable section

/-- Raise only the tolerance exponent. The existing coefficient is retained
before every eligible second scale, and C is unchanged. -/
theorem balanced_residual_mono_tolerance (d : Nat.Primes) (M : ℕ) [NeZero M]
    (s t C x : ℝ) (hst : s ≤ t) (h : balanced_residual d M s C x) :
    balanced_residual d M t C x := by
  obtain ⟨hs, hC, hx, A, hA0, hA1, hAall⟩ := h
  refine ⟨lt_of_lt_of_le hs hst, hC, hx, A, hA0, hA1, ?_⟩
  intro u hu0 hu1
  have hp : x ^ (-1 / 2 + s) ≤ x ^ (-1 / 2 + t) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by linarith)
  exact (hAall u hu0 hu1).trans (mul_le_mul_of_nonneg_left hp hC.le)

/-- The prime, its fixed constant and all complete windows are preserved. -/
theorem balancedGood_mono_tolerance (s t : ℝ) (d : Nat.Primes) (hst : s ≤ t)
    (h : balancedGood s d) : balancedGood t d := by
  obtain ⟨hd, C, hC, hwin⟩ := h
  refine ⟨hd, C, hC, ?_⟩
  intro B
  obtain ⟨Y, hY, hwhole⟩ := hwin B
  refine ⟨Y, hY, ?_⟩
  intro x hx
  exact balanced_residual_mono_tolerance d 18480 s t C x hst (hwhole x hx)

/-- Count-richness passes to the larger actual good-prime set. -/
theorem countRich_balancedGood_mono_tolerance (s t : ℝ) (hst : s ≤ t)
    (h : CountRich {d : Nat.Primes | balancedGood s d}) :
    CountRich {d : Nat.Primes | balancedGood t d} := by
  classical
  intro ε hε hε1 B
  obtain ⟨X, hX, hcount⟩ := h ε hε hε1 B
  refine ⟨X, hX, hcount.trans ?_⟩
  have hc : primeCountBelow {d : Nat.Primes | balancedGood s d} X ≤
      primeCountBelow {d : Nat.Primes | balancedGood t d} X := by
    unfold primeCountBelow
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hnrange, d, hdn, hd⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨hnrange, d, hdn, balancedGood_mono_tolerance s t d hst hd⟩
  exact_mod_cast hc

/-- Exact all-positive/small-positive equivalence at the frozen target.
It closes the exponent-extension step, but supplies no good-prime population.
For a requested s, the proof uses min(s, 3/16) and retains its witnesses. -/
theorem balanced_supplier_iff_small_tolerance :
    independent_slack_or_balanced_supplier_balanced_windows_target ↔
      ∀ s : ℝ, 0 < s → s < 3 / 8 → CountRich {d : Nat.Primes | balancedGood s d} := by
  constructor
  · intro h s hs _
    exact h s hs
  · intro h s hs
    let s₀ : ℝ := min s (3 / 16)
    have hs₀ : 0 < s₀ := by
      dsimp [s₀]
      exact lt_min hs (by norm_num)
    have hs₀upper : s₀ < 3 / 8 :=
      (min_le_right s (3 / 16 : ℝ)).trans_lt (by norm_num)
    exact countRich_balancedGood_mono_tolerance s₀ s (min_le_left _ _)
      (h s₀ hs₀ hs₀upper)

end
end Zeta23Arithmetic.Research.Step4Compression.S34Slack

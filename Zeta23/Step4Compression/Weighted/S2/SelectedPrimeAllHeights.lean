import Zeta23.Step4Compression.Weighted.S2.SelectedPrimeConsequences
import Zeta23.Step4Compression.Weighted.S2.ResidueQuantization

/-!
The full selected-prime supplier permits a height-independent prime selection
at each exponent. This is a necessary-and-sufficient reformulation of the
original actual S2.04 proposition, not a proof of either supplier.

The forward direction uses the full supplier to exclude every untwisted zero
right of one half, and its instance at a smaller exponent and height zero to
force all-height residue cancellation for one fixed prime. The exact equality
of natural-number order sums then excludes every twisted zero at the requested
exponent. No contour/nonvanishing premise is added, no characterwise matching
is assumed, and no hybrid supplier or calibration is imported.

The actual analytic definitions and polar/Landau support retain the
Alpöge / Claude / Anthropic attribution and lsernau/grh-lean revision
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/

noncomputable section
open DirichletCharacter Filter
open scoped BigOperators

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted

private theorem twisted_nonvanishing_of_zero_residue_and_untwisted
    (d : Nat.Primes) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (huntwisted : ∀ χ : DirichletCharacter ℂ 18480, entireL χ ρ ≠ 0)
    (hcancel : weightedResidue d ρ = 0)
    (χ : DirichletCharacter ℂ 18480) :
    entireL (quadTwist χ (d : ℕ)) ρ ≠ 0 := by
  classical
  have horders := (weightedResidue_eq_zero_iff_total_orders_eq d hρ0 hρ1).mp hcancel
  have hsum : (∑ ξ : DirichletCharacter ℂ 18480,
      analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) ρ) = 0 := by
    rw [← horders]
    apply Finset.sum_eq_zero
    intro ξ _
    exact (tendsto_sub_mul_logDeriv_entireL ξ).1.mpr (huntwisted ξ)
  have hle : analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) ρ ≤
      ∑ ξ : DirichletCharacter ℂ 18480,
        analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) ρ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  rw [hsum] at hle
  exact (tendsto_sub_mul_logDeriv_entireL (quadTwist χ (d : ℕ))).1.mp
    (Nat.le_zero.mp hle)

/-- In the full exponent family, the allowed prime may be selected before
every finite height. The prime may still depend on the exponent, and the
statement supplies no rich population. Its left side remains an open actual
arithmetic obligation. -/
theorem selected_prime_pointwise_supplier_iff_all_heights :
    selected_prime_pointwise_supplier_target ↔
    ∀ β : ℝ, 1 / 2 < β → β < 1 →
      ∃ d : Nat.Primes, AllowedPrime d ∧
        (∀ T : ℝ, 0 ≤ T → TwistsAvoid d β T) ∧
        ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1) := by
  constructor
  · intro hs β hβ hβ1
    obtain ⟨α, hα, hαβ⟩ := exists_between hβ
    obtain ⟨d, hd, hAvoid, hupper⟩ := hs α 0 hα (hαβ.trans hβ1) le_rfl
    have htwisted (χ : DirichletCharacter ℂ 18480) (ρ : ℂ)
        (hρ : β ≤ ρ.re) : entireL (quadTwist χ (d : ℕ)) ρ ≠ 0 := by
      by_cases h1 : 1 ≤ ρ.re
      · exact entireL_ne_zero _ h1
      have hpos : 0 < ρ.re := by linarith
      have hρ0 : ρ ≠ 0 := by
        intro heq
        simpa [heq] using hpos
      have hρ1 : ρ ≠ 1 := by
        intro heq
        exact h1 (by simp [heq])
      apply twisted_nonvanishing_of_zero_residue_and_untwisted d hρ0 hρ1
      · intro ξ
        exact untwisted_nonvanishing_of_selected_prime_pointwise_supplier
          hs ξ (hβ.trans_le hρ)
      · exact weightedResidue_eq_zero_of_selected_prime_upper d α 0 hd hα
          le_rfl hAvoid hupper (hαβ.trans_le hρ)
    refine ⟨d, hd, ?_, ?_⟩
    · intro T _ χ ρ hρ _
      exact htwisted χ ρ hρ
    · filter_upwards [hupper, eventually_ge_atTop (1 : ℝ)] with x hu hx
      exact hu.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  · intro hs β T hβ hβ1 hT
    obtain ⟨d, hd, hAvoid, hupper⟩ := hs β hβ hβ1
    exact ⟨d, hd, hAvoid T hT, hupper⟩

end Zeta23.Step4Compression.Weighted.S2

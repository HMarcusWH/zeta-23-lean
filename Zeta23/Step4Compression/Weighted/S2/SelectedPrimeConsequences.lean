import Zeta23.Step4Compression.Weighted.S2.Targets

/-! Necessary consequences of the selected fixed-prime pointwise bound.

The supplier stays an explicit hypothesis. These deductions use the actual
signed residue and the retained polar/Landau lemmas; they do not import the
hybrid supplier, a calibration theorem, or a closed arithmetic upper bound.
In particular, choosing only one prime does not permit cancellation at an
untwisted zero where the same prime satisfies twist avoidance.
-/

noncomputable section
open DirichletCharacter Filter
open scoped BigOperators

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted

/-- Twist avoidance leaves a strictly positive total untwisted multiplicity
at any untwisted character zero in the specified band. No zeta-specific
assumption is needed. The endpoints 0 and 1 are excluded explicitly. -/
theorem weightedResidue_ne_zero_of_untwisted_zero
    {d : Nat.Primes} {b T : ℝ} {ρ : ℂ} (hρ0 : 0 < ρ.re)
    (χ : DirichletCharacter ℂ 18480) (hz : entireL χ ρ = 0)
    (hr : b ≤ ρ.re) (hi : |ρ.im| ≤ T) (hAvoid : TwistsAvoid d b T) :
    weightedResidue d ρ ≠ 0 := by
  classical
  have hρne0 : ρ ≠ 0 := by
    rintro rfl
    simpa using hρ0
  have hρne1 : ρ ≠ 1 := by
    intro heq
    exact (entireL_ne_zero χ (s := ρ) (by simp [heq])) hz
  have hTwisted (ξ : DirichletCharacter ℂ 18480) :
      analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) ρ = 0 :=
    (tendsto_sub_mul_logDeriv_entireL (quadTwist ξ (d : ℕ))).1.mpr
      (hAvoid ξ ρ hr hi)
  have hOrder : 0 < analyticOrderNatAt (entireL χ) ρ := by
    apply Nat.pos_of_ne_zero
    intro he
    exact ((tendsto_sub_mul_logDeriv_entireL χ).1.mp he) hz
  have hSum : 0 < ∑ ξ : DirichletCharacter ℂ 18480,
      analyticOrderNatAt (entireL ξ) ρ := by
    refine hOrder.trans_le ?_
    exact Finset.single_le_sum
      (f := fun ξ : DirichletCharacter ℂ 18480 => analyticOrderNatAt (entireL ξ) ρ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  have hn : ((∑ ξ : DirichletCharacter ℂ 18480,
      analyticOrderNatAt (entireL ξ) ρ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hSum.ne'
  have htot : (Nat.totient 18480 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by norm_num : 0 < 18480)).ne'
  have hEval : weightedResidue d ρ =
      ((∑ ξ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL ξ) ρ : ℕ) : ℂ) /
        (Nat.totient 18480 : ℂ) / (ρ * (1 - ρ)) := by
    simp only [weightedResidue, hTwisted, Nat.cast_zero, sub_zero, Nat.cast_sum]
  rw [hEval]
  exact div_ne_zero (div_ne_zero hn htot)
    (mul_ne_zero hρne0 (sub_ne_zero.mpr (Ne.symm hρne1)))

/-- A fixed-prime eventual upper and its real-axis twist avoidance force
every residue strictly to the right of β to vanish. The conclusion has no
height cutoff: only the real-axis sign condition uses the finite-band input. -/
theorem weightedResidue_eq_zero_of_selected_prime_upper
    (d : Nat.Primes) (β T : ℝ) (hd : AllowedPrime d)
    (hβ : 1 / 2 < β) (hT : 0 ≤ T) (hAvoid : TwistsAvoid d β T)
    (hupper : ∀ᶠ x : ℝ in atTop,
      primeError (d : ℕ) 18480 x ≤ x ^ (β - 1))
    {ρ : ℂ} (hr : β < ρ.re) : weightedResidue d ρ = 0 := by
  have hreal : ∀ x : ℝ, β < x → 0 ≤ (weightedResidue d (x : ℂ)).re := by
    intro x hx
    by_cases hz : weightedResidue d (x : ℂ) = 0
    · simp [hz]
    · exact (weightedResidue_positive_real hβ hT hAvoid x hx hz).1.le
  have he : ∀ᶠ v : ℝ in atTop,
      primeError (d : ℕ) 18480 (Real.exp v) ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually hupper] with v hv
    rw [Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp] at hv
    simpa [mul_comm] using hv
  exact (isPolar_weighted_primeError d hd).landau
    (show 0 < β by linarith) hreal he hr

/-- One selected prime with the eventual pointwise upper excludes all
untwisted character zeros in the same finite-height avoided band. -/
theorem untwisted_nonvanishing_of_selected_prime_upper
    (d : Nat.Primes) (β T : ℝ) (hd : AllowedPrime d)
    (hβ : 1 / 2 < β) (hT : 0 ≤ T) (hAvoid : TwistsAvoid d β T)
    (hupper : ∀ᶠ x : ℝ in atTop,
      primeError (d : ℕ) 18480 x ≤ x ^ (β - 1))
    (χ : DirichletCharacter ℂ 18480) {ρ : ℂ}
    (hr : β < ρ.re) (hi : |ρ.im| ≤ T) : entireL χ ρ ≠ 0 := by
  intro hz
  exact (weightedResidue_ne_zero_of_untwisted_zero (by linarith) χ hz hr.le hi hAvoid)
    (weightedResidue_eq_zero_of_selected_prime_upper d β T hd hβ hT hAvoid hupper hr)

/-- The exact S2 supplier implies right-half-plane nonvanishing for every
untwisted character modulo 18480. This conditional consequence identifies
the strength of selected-prime supply; it does not prove that supply. -/
theorem untwisted_nonvanishing_of_selected_prime_pointwise_supplier
    (hs : selected_prime_pointwise_supplier_target)
    (χ : DirichletCharacter ℂ 18480) {ρ : ℂ}
    (hr : 1 / 2 < ρ.re) : entireL χ ρ ≠ 0 := by
  by_cases h1 : 1 ≤ ρ.re
  · exact entireL_ne_zero χ h1
  have hρ1 : ρ.re < 1 := lt_of_not_ge h1
  obtain ⟨β, hβ, hbρ⟩ := exists_between hr
  have hβ1 : β < 1 := hbρ.trans hρ1
  obtain ⟨d, hd, hAvoid, hu⟩ := hs β |ρ.im| hβ hβ1 (abs_nonneg _)
  exact untwisted_nonvanishing_of_selected_prime_upper
    d β |ρ.im| hd hβ (abs_nonneg _) hAvoid hu χ hbρ le_rfl

/-- If an untwisted zero survives in the avoided band, the same fixed prime
violates the proposed pointwise upper at arbitrarily late real horizons.
Thus a finite collection of favorable observations cannot supply the
eventual bound required by S2. -/
theorem cofinal_primeError_violations_of_untwisted_zero
    (d : Nat.Primes) (β T : ℝ) (hd : AllowedPrime d)
    (hβ : 1 / 2 < β) (hT : 0 ≤ T) (hAvoid : TwistsAvoid d β T)
    (χ : DirichletCharacter ℂ 18480) {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hr : β < ρ.re) (hi : |ρ.im| ≤ T) :
    ∀ B : ℝ, ∃ x : ℝ, B ≤ x ∧
      x ^ (β - 1) < primeError (d : ℕ) 18480 x := by
  intro B
  by_contra! h
  have hupper : ∀ᶠ x : ℝ in atTop,
      primeError (d : ℕ) 18480 x ≤ x ^ (β - 1) := by
    filter_upwards [eventually_ge_atTop B] with x hx
    exact h x hx
  exact (untwisted_nonvanishing_of_selected_prime_upper
    d β T hd hβ hT hAvoid hupper χ hr hi) hz

end Zeta23.Step4Compression.Weighted.S2

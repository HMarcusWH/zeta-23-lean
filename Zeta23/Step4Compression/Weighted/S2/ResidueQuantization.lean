import Zeta23.OPICATerminal.Analytic.Weighted.PrimeErrorSource

/-!
Quantitative rigidity of the actual signed residue. After the fixed totient
and the pole denominator are removed, the residue is the difference of two
natural-number multiplicity sums. A nonzero difference has norm at least one.

These are restrictions on the arithmetic source, not a prime selector or a
proof of the full selected-prime supplier. In particular, finite-height
numerical cancellation does not supply the all-height cancellation estimate.
The definitions of the underlying analytic orders retain their Alpoge / Claude /
Anthropic provenance through `Zeta23Arithmetic`; no source theorem is renamed.
-/

noncomputable section
open DirichletCharacter
open scoped BigOperators

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted

private theorem weightedResidue_as_order_difference (d : Nat.Primes) (ρ : ℂ) :
    weightedResidue d ρ =
      (((∑ χ : DirichletCharacter ℂ 18480,
          analyticOrderNatAt (entireL χ) ρ : ℕ) : ℂ) -
        ((∑ χ : DirichletCharacter ℂ 18480,
          analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) ρ : ℕ) : ℂ)) /
        (Nat.totient 18480 : ℂ) / (ρ * (1 - ρ)) := by
  classical
  simp only [weightedResidue, Finset.sum_sub_distrib, Nat.cast_sum]

/-- Cancellation is equality of total multiplicities, with subtraction in
the complex numbers before division. It need not match characters pairwise. -/
theorem weightedResidue_eq_zero_iff_total_orders_eq
    (d : Nat.Primes) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    weightedResidue d ρ = 0 ↔
      (∑ χ : DirichletCharacter ℂ 18480,
        analyticOrderNatAt (entireL χ) ρ) =
      ∑ χ : DirichletCharacter ℂ 18480,
        analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) ρ := by
  classical
  have hφ : (Nat.totient 18480 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by norm_num : 0 < 18480)).ne'
  have hden : ρ * (1 - ρ) ≠ 0 :=
    mul_ne_zero hρ0 (sub_ne_zero.mpr (Ne.symm hρ1))
  rw [weightedResidue_as_order_difference]
  simp only [div_eq_zero_iff, hφ, hden, or_false, sub_eq_zero, Nat.cast_inj]

private theorem one_le_norm_nat_difference {u v : ℕ} (h : u ≠ v) :
    1 ≤ ‖((u : ℂ) - (v : ℂ))‖ := by
  have hcast : ((u : ℂ) - (v : ℂ)) = (((u : ℝ) - (v : ℝ) : ℝ) : ℂ) := by
    push_cast <;> rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with huv | hvu
  · have hgap : (u : ℝ) + 1 ≤ (v : ℝ) := by
      exact_mod_cast (show u + 1 ≤ v from huv)
    have hneg := neg_le_abs ((u : ℝ) - (v : ℝ))
    linarith
  · have hgap : (v : ℝ) + 1 ≤ (u : ℝ) := by
      exact_mod_cast (show v + 1 ≤ u from hvu)
    have hpos := le_abs_self ((u : ℝ) - (v : ℝ))
    linarith

/-- The scale-normalized nonzero residue has norm at least one. No allowed
prime, twist avoidance, zero-location, or contour hypothesis is needed. -/
theorem one_le_normalized_weightedResidue_of_ne_zero
    (d : Nat.Primes) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hne : weightedResidue d ρ ≠ 0) :
    1 ≤ (Nat.totient 18480 : ℝ) * ‖ρ * (1 - ρ)‖ * ‖weightedResidue d ρ‖ := by
  classical
  let u : ℕ := ∑ χ : DirichletCharacter ℂ 18480,
    analyticOrderNatAt (entireL χ) ρ
  let v : ℕ := ∑ χ : DirichletCharacter ℂ 18480,
    analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) ρ
  have huv : u ≠ v := fun h => hne
    ((weightedResidue_eq_zero_iff_total_orders_eq d hρ0 hρ1).mpr h)
  have hφ : (Nat.totient 18480 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by norm_num : 0 < 18480)).ne'
  have hden : ρ * (1 - ρ) ≠ 0 :=
    mul_ne_zero hρ0 (sub_ne_zero.mpr (Ne.symm hρ1))
  have hnormalized : (Nat.totient 18480 : ℂ) * (ρ * (1 - ρ)) *
      weightedResidue d ρ = (u : ℂ) - (v : ℂ) := by
    rw [weightedResidue_as_order_difference]
    change (Nat.totient 18480 : ℂ) * (ρ * (1 - ρ)) *
      (((u : ℂ) - (v : ℂ)) / (Nat.totient 18480 : ℂ) / (ρ * (1 - ρ))) = _
    field_simp [hφ, hden] <;> ring
  have hnorm : (Nat.totient 18480 : ℝ) * ‖ρ * (1 - ρ)‖ *
      ‖weightedResidue d ρ‖ = ‖((u : ℂ) - (v : ℂ))‖ := by
    simpa only [norm_mul, Complex.norm_natCast] using congrArg norm hnormalized
  rw [hnorm]
  exact one_le_norm_nat_difference huv

/-- Strictly subunit normalized error is exact cancellation. Replacing `<`
with `≤` would permit multiplicity imbalance one and is unjustified. -/
theorem weightedResidue_eq_zero_of_normalized_norm_lt_one
    (d : Nat.Primes) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hsmall : (Nat.totient 18480 : ℝ) * ‖ρ * (1 - ρ)‖ *
      ‖weightedResidue d ρ‖ < 1) :
    weightedResidue d ρ = 0 := by
  by_contra hne
  exact (not_lt_of_ge (one_le_normalized_weightedResidue_of_ne_zero d hρ0 hρ1 hne))
    hsmall

/-- A nonzero actual residue in a finite strip/height box has a quantitative
minimum magnitude. The separation scale decreases quadratically with height. -/
theorem one_le_height_scaled_weightedResidue_of_ne_zero
    (d : Nat.Primes) {ρ : ℂ} {T : ℝ}
    (hσ0 : 0 < ρ.re) (hσ1 : ρ.re < 1) (hheight : |ρ.im| ≤ T)
    (hne : weightedResidue d ρ ≠ 0) :
    1 ≤ (Nat.totient 18480 : ℝ) * (1 + T ^ 2) * ‖weightedResidue d ρ‖ := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    simpa [h] using hσ0
  have hρ1 : ρ ≠ 1 := by
    intro h
    simpa [h] using hσ1
  have him : ρ.im ^ 2 ≤ T ^ 2 := by
    have h := abs_le.mp hheight
    nlinarith [mul_nonneg (show 0 ≤ T - ρ.im by linarith)
      (show 0 ≤ T + ρ.im by linarith)]
  have hsquare : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsquare' : ‖1 - ρ‖ ^ 2 = (1 - ρ.re) ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have hden : ‖ρ * (1 - ρ)‖ ≤ 1 + T ^ 2 := by
    rw [norm_mul]
    nlinarith [sq_nonneg (‖ρ‖ - ‖1 - ρ‖),
      mul_nonneg hσ0.le (sub_nonneg.mpr hσ1.le)]
  exact (one_le_normalized_weightedResidue_of_ne_zero d hρ0 hρ1 hne).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)) (norm_nonneg _))

end Zeta23.Step4Compression.Weighted.S2

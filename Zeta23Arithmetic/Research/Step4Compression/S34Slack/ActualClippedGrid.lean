import Zeta23Arithmetic.Research.Step4Compression.Continuation.FixedPrimeBalancedSelector
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.BalancedTolerance

/-! Actual arithmetic right-endpoint transport and complete-window grid reduction.

The first three roots use positivity of the actual `lambdaClass` weights and
`primeError_eq_sum`, not an abstract regularity assumption. The final two roots
retain an explicit absolute-tail premise and the existing retained M51 selector
inside `balanced_good_iff_pointwise_window_good`. No tail or population is supplied.

The source prime-error identity retains Alpoge / Claude / Anthropic attribution,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
Initial literal fixtures precede this candidate in the R3 fixture history.
Three implication/equivalence parentheses were subsequently corrected after this
source draft and before compilation; that fixture correction is retrospective.
Candidate source only until the original qualification gates are executed. -/
noncomputable section
open Real Set Filter Finset
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Analytic.GWIN
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- The nonnegative arithmetic ramp sum is monotone. Only its logarithmic
centering contributes to the cost of moving from x to a right endpoint z. -/
theorem primeError_right_transport (d M : ℕ) [Fact d.Prime] [NeZero M]
    (x z : ℝ) (hx : 0 < x) (hxz : x ≤ z) :
    primeError d M x ≤ primeError d M z +
      (Real.log z - Real.log x) / (Nat.totient M : ℝ) := by
  let A : ℕ := Nat.ceil z
  have hz : 0 < z := hx.trans_le hxz
  have hAz : z ≤ (A : ℝ) := Nat.le_ceil z
  have hAx : x ≤ (A : ℝ) := hxz.trans hAz
  have hA0 : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
  have hsum :
      (∑ ν ∈ Finset.Icc 1 A,
        lambdaClass d M ν * ((A : ℝ) / ν - A / x)⁺ / A) ≤
      ∑ ν ∈ Finset.Icc 1 A,
        lambdaClass d M ν * ((A : ℝ) / ν - A / z)⁺ / A := by
    apply Finset.sum_le_sum
    intro ν _
    have hdiv : (A : ℝ) / z ≤ A / x :=
      div_le_div_of_nonneg_left hA0 hx hxz
    have hpos : ((A : ℝ) / ν - A / x)⁺ ≤ ((A : ℝ) / ν - A / z)⁺ := by
      exact sup_le_sup (sub_le_sub_left hdiv _) le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpos (lambdaClass_nonneg_and_abs_le d M ν).1) hA0
  rw [primeError_eq_sum A hx hAx, primeError_eq_sum A hz hAz, sub_div]
  linarith only [hsum]

/-- A right sample within D*x^(1/2+s) supplies the entire intervening point,
with the exact amplitude loss D/phi(M). No analytic tail is used. -/
theorem primeError_power_mesh_bound (d M : ℕ) [Fact d.Prime] [NeZero M]
    (s C D x z : ℝ) (hs : s ≤ 1 / 2) (hC : 0 ≤ C) (hx : 0 < x)
    (hxz : x ≤ z) (hgap : z - x ≤ D * x ^ (1 / 2 + s))
    (hzbound : primeError d M z ≤ C * z ^ (-1 / 2 + s)) :
    primeError d M x ≤ (C + D / (Nat.totient M : ℝ)) * x ^ (-1 / 2 + s) := by
  have hz : 0 < z := hx.trans_le hxz
  have hφ : 0 < (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hlog : Real.log z - Real.log x ≤ (z - x) / x := by
    calc
      _ = Real.log (z / x) := (Real.log_div hz.ne' hx.ne').symm
      _ ≤ z / x - 1 := Real.log_le_sub_one_of_pos (div_pos hz hx)
      _ = (z - x) / x := by field_simp [hx.ne'] <;> ring
  have hlogφ : (Real.log z - Real.log x) / (Nat.totient M : ℝ) ≤
      (z - x) / x / (Nat.totient M : ℝ) :=
    div_le_div_of_nonneg_right hlog hφ.le
  have hgapφ : (z - x) / x / (Nat.totient M : ℝ) ≤
      (D * x ^ (1 / 2 + s)) / x / (Nat.totient M : ℝ) :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hgap hx.le) hφ.le
  have hscale : (D * x ^ (1 / 2 + s)) / x / (Nat.totient M : ℝ) =
      (D / (Nat.totient M : ℝ)) * x ^ (-1 / 2 + s) := by
    rw [show (1 / 2 + s : ℝ) = (-1 / 2 + s) + 1 by ring,
      Real.rpow_add_one hx.ne']
    field_simp [hx.ne', hφ.ne'] <;> ring
  have hpower : z ^ (-1 / 2 + s) ≤ x ^ (-1 / 2 + s) :=
    Real.rpow_le_rpow_of_nonpos hx hxz (by linarith)
  calc
    primeError d M x ≤ primeError d M z +
        (Real.log z - Real.log x) / (Nat.totient M : ℝ) :=
      primeError_right_transport d M x z hx hxz
    _ ≤ C * x ^ (-1 / 2 + s) +
        (D / (Nat.totient M : ℝ)) * x ^ (-1 / 2 + s) :=
      add_le_add (hzbound.trans (mul_le_mul_of_nonneg_left hpower hC))
        (hlogφ.trans (hgapφ.trans_eq hscale))
    _ = _ := by ring

/-- Complete actual one-sided windows are equivalent to this explicit finite
right grid. The last sample is clipped to the original endpoint. In the reverse
direction the fixed amplitude changes from C to C+1/phi(18480), independently
of Y and the prime. All original closed-window points remain covered. -/
theorem pointwise_window_good_iff_clipped_grid (s : ℝ) (d : Nat.Primes)
    (hs : 0 < s) (hsupper : s ≤ 1 / 2) :
    PointwiseWindowGood s d ↔
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ j : ℕ,
        j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
        primeError (d : ℕ) 18480
            (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
          C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
            (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)) := by
  constructor
  · rintro ⟨hd, C, hC, hall⟩
    refine ⟨hd, C, hC, ?_⟩
    intro B
    obtain ⟨Y, hY, hw⟩ := hall B
    have hY2 : (2 : ℝ) ≤ Y := (le_max_right B 2).trans hY
    have hY1 : (1 : ℝ) ≤ Y := by linarith
    have hwide : Y ≤ Y ^ (3 / 2 : ℝ) := by
      calc
        Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    refine ⟨Y, hY, ?_⟩
    intro j _
    apply hw
    refine ⟨le_min ?_ hwide, min_le_right _ _⟩
    have hstep : 0 ≤ Y ^ (1 / 2 + s) := Real.rpow_nonneg (by linarith) _
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep)
  · rintro ⟨hd, C, hC, hall⟩
    have hφ : 0 < (Nat.totient 18480 : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < (18480 : ℕ))
    refine ⟨hd, C + 1 / (Nat.totient 18480 : ℝ),
      add_pos hC (div_pos zero_lt_one hφ), ?_⟩
    intro B
    obtain ⟨Y, hY, hw⟩ := hall B
    refine ⟨Y, hY, ?_⟩
    intro x hxIcc
    have hY2 : (2 : ℝ) ≤ Y := (le_max_right B 2).trans hY
    have hYpos : 0 < Y := by linarith
    have hxpos : 0 < x := hYpos.trans_le hxIcc.1
    let h : ℝ := Y ^ (1 / 2 + s)
    have hh : 0 < h := Real.rpow_pos_of_pos hYpos _
    let j : ℕ := Nat.ceil ((x - Y) / h)
    have hj : j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / h) :=
      Nat.ceil_mono (div_le_div_of_nonneg_right
        (sub_le_sub_right hxIcc.2 Y) hh.le)
    have hsample := hw j (by simpa only [h] using hj)
    have hceil : (x - Y) / h ≤ (j : ℝ) := Nat.le_ceil _
    have hright : x - Y ≤ (j : ℝ) * h := (div_le_iff₀ hh).mp hceil
    have hgrid : x ≤ min (Y + (j : ℝ) * h) (Y ^ (3 / 2 : ℝ)) :=
      le_min (by linarith only [hright]) hxIcc.2
    have hceilupper : (j : ℝ) < (x - Y) / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hxIcc.1) hh.le)
    have hmul := mul_lt_mul_of_pos_right hceilupper hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hmul
    have hgridgap : min (Y + (j : ℝ) * h) (Y ^ (3 / 2 : ℝ)) - x ≤ h := by
      have hm := min_le_left (Y + (j : ℝ) * h) (Y ^ (3 / 2 : ℝ))
      linarith only [hm, hmul]
    have hsteple : h ≤ x ^ (1 / 2 + s) :=
      Real.rpow_le_rpow hYpos.le hxIcc.1 (by linarith)
    exact primeError_power_mesh_bound (d : ℕ) 18480 s C 1 x
      (min (Y + (j : ℝ) * h) (Y ^ (3 / 2 : ℝ))) hsupper hC.le hxpos hgrid
      (by simpa only [one_mul] using hgridgap.trans hsteple) hsample

/-- The exact balanced target is connected to the arithmetic grid through the
existing equivalence. The absolute tail remains an explicit premise; the
balanced-to-pointwise direction retains the original M51 signed selector. -/
theorem balanced_good_iff_clipped_grid (s : ℝ) (d : Nat.Primes)
    (hs : 0 < s) (hsupper : s ≤ 1 / 2)
    (tail : EighthPowerTail (primeError (d : ℕ) 18480)) :
    balancedGood s d ↔
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ j : ℕ,
        j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
        primeError (d : ℕ) 18480
            (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
          C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
            (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)) :=
  (balanced_good_iff_pointwise_window_good hs tail).trans
    (pointwise_window_good_iff_clipped_grid s d hs hsupper)

/-- Exact reduction of S34S.08 balanced windows to the new finite arithmetic
checks at small tolerances. The per-prime tail family is explicitly retained;
this theorem neither proves that family nor the CountRich premise. -/
theorem balanced_supplier_iff_small_clipped_grid
    (tail : ∀ d : Nat.Primes, AllowedPrime d → EighthPowerTail (primeError (d : ℕ) 18480)) :
    independent_slack_or_balanced_supplier_balanced_windows_target ↔
    ∀ s : ℝ, 0 < s → s < 3 / 8 →
      CountRich {d : Nat.Primes | AllowedPrime d ∧
        ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
          ∀ j : ℕ,
            j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
            primeError (d : ℕ) 18480
                (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
              C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
                (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)} := by
  rw [balanced_supplier_iff_small_tolerance]
  apply forall_congr'
  intro s
  apply imp_congr_right
  intro hs
  apply imp_congr_right
  intro hsmall
  have hsets : {d : Nat.Primes | balancedGood s d} =
      {d : Nat.Primes | AllowedPrime d ∧
        ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
          ∀ j : ℕ,
            j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
            primeError (d : ℕ) 18480
                (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
              C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
                (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)} := by
    ext d
    by_cases hd : AllowedPrime d
    · exact balanced_good_iff_clipped_grid s d hs (by linarith) (tail d hd)
    · constructor
      · intro h
        exact (hd h.1).elim
      · intro h
        exact (hd h.1).elim
  rw [hsets]

end Zeta23Arithmetic.Research.Step4Compression.S34Slack

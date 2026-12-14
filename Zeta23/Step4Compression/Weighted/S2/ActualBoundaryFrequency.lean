import Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro
import Zeta23.Step4Compression.Weighted.S2.BoundaryFrequencyPSD
import Zeta23.Step4Compression.Weighted.S2.EndpointResidueControl
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorClosedEndpoint

/-! Actual signed occurrences and the normalized-prime-error bridge.
Boundary-series extraction itself needs no SevenEighthsNonvanishing premise:
it does not assert that the full error has no terms to its right. The actual
full-error and PSD roots retain that premise explicitly.

The arithmetic formulas and signed multiplicity conventions retain attribution
to Alpöge / Claude / Anthropic and port provenance
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0).
This isolated source is a proposed proof, not an admission or qualification receipt. -/

noncomputable section
open Filter Complex Set MeasureTheory
open scoped Topology Interval
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro
open Zeta23.Step4Compression.Analytic.Perron
open Zeta23.Step4Compression.Weighted.S2

namespace Zeta23.Step4Compression.Weighted.S2

abbrev BoundaryOccurrence (d : Nat.Primes) :=
  {j : PrimeErrorZeroOccurrence d // (primeErrorZero d j).re = (7 : ℝ) / 8}

def coefficient (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) : ℂ :=
  primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1))

private instance occurrenceCountable (d : Nat.Primes) : Countable (PrimeErrorZeroOccurrence d) := by
  let enc : PrimeErrorZeroOccurrence d →
      (n : ℕ) × {j : PrimeErrorZeroOccurrence d // zeroHeightBand (primeErrorZero d j) = n} :=
    fun j => ⟨zeroHeightBand (primeErrorZero d j), j, rfl⟩
  have hinj : Function.Injective enc := by
    intro a b h
    exact congrArg (fun z => z.2.1) h
  exact hinj.countable

theorem boundary_coefficient_fibre (d : Nat.Primes) (τ : ℝ) :
    (∑' j : BoundaryOccurrence d,
      if (primeErrorZero d j.1).im = τ then coefficient d j.1 else 0) =
      weightedResidue d ((7 : ℂ) / 8 + (τ : ℂ) * I) := by
  classical
  let ρ : ℂ := (7 : ℂ) / 8 + (τ : ℂ) * I
  have hρre : ρ.re = (7 : ℝ) / 8 := by simp [ρ]
  have hρim : ρ.im = τ := by simp [ρ]
  let z₀ : {z : ℂ // 0 < z.re ∧ z.re < 1} := ⟨ρ, by rw [hρre]; norm_num⟩
  let f : PrimeErrorZeroOccurrence d → ℂ :=
    fun j => if primeErrorZero d j = ρ then coefficient d j else 0
  have hs : Summable f := by
    apply (summable_primeError_zero_residue_norm d).of_norm_bounded
    intro j
    dsimp [f]
    split_ifs <;> simp [coefficient]
  have he : (∑' j : BoundaryOccurrence d,
      if (primeErrorZero d j.1).im = τ then coefficient d j.1 else 0) = ∑' j, f j := by
    rw [tsum_subtype {j : PrimeErrorZeroOccurrence d | (primeErrorZero d j).re = (7 : ℝ) / 8}
      (fun j => if (primeErrorZero d j).im = τ then coefficient d j else 0)]
    apply tsum_congr
    intro j
    have heq : primeErrorZero d j = ρ ↔
        (primeErrorZero d j).re = (7 : ℝ) / 8 ∧ (primeErrorZero d j).im = τ := by
      rw [Complex.ext_iff, hρre, hρim]
    simp only [Set.indicator_apply, Set.mem_setOf_eq, f, heq]
    split_ifs <;> simp_all
  rw [he, hs.tsum_sigma]
  rw [tsum_eq_single z₀]
  · rw [tsum_fintype, Fintype.sum_sigma]
    simpa only [f, z₀, primeErrorZero, if_pos rfl, coefficient, primeErrorZeroWeight] using
      primeError_occurrences_at d ρ
  · intro z hz
    have hne : z.1 ≠ ρ := by
      intro e
      exact hz (Subtype.ext e)
    apply tsum_eq_zero
    intro q
    simp [f, primeErrorZero, hne]

theorem actual_boundary_series_cesaro (d : Nat.Primes) (τ : ℝ) :
    Tendsto (fun L : ℝ => mean (fun t =>
      (∑' j : BoundaryOccurrence d, coefficient d j.1 *
        wave (primeErrorZero d j.1).im t) * wave (-τ) t) L)
      atTop (𝓝 (weightedResidue d ((7 : ℂ) / 8 + (τ : ℂ) * I))) := by
  have hs : Summable fun j : BoundaryOccurrence d => ‖coefficient d j.1‖ :=
    (summable_primeError_zero_residue_norm d).subtype _
  have h := coefficient_extraction (fun j : BoundaryOccurrence d => coefficient d j.1)
    (fun j : BoundaryOccurrence d => (primeErrorZero d j.1).im) hs τ
  rw [boundary_coefficient_fibre] at h
  exact h

def boundarySeries (d : Nat.Primes) (t : ℝ) : ℂ :=
  ∑' j : BoundaryOccurrence d, coefficient d j.1 * wave (primeErrorZero d j.1).im t

def normalizedError (d : Nat.Primes) (t : ℝ) : ℂ :=
  ((Real.exp (t / 8) * primeError (d : ℕ) 18480 (Real.exp t) : ℝ) : ℂ)

private theorem summable_occurrence_powers (d : Nat.Primes) {x : ℝ} (hx : 1 ≤ x) :
    Summable fun j => coefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1) := by
  apply (summable_primeError_zero_residue_norm d).of_norm_bounded
  intro j
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.rpow_le_one_of_one_le_of_nonpos hx
  rw [Complex.sub_re, Complex.one_re]
  exact sub_nonpos.mpr j.1.2.2.le

private theorem exp_boundary_power (t : ℝ) (ρ : ℂ) (hρ : ρ.re = (7 : ℝ) / 8) :
    (Real.exp (t / 8) : ℂ) * (Real.exp t : ℂ) ^ (ρ - 1) = wave ρ.im t := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))]
  rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  rw [Complex.ofReal_exp, ← Complex.exp_add, wave]
  congr 1
  have hr : ρ = (7 : ℂ) / 8 + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hρ]
  rw [hr]
  push_cast
  ring

private theorem normalization_cancel (t : ℝ) :
    Real.exp (t / 8) * (Real.exp t) ^ ((7 : ℝ) / 8 - 1) = 1 := by
  rw [← Real.exp_mul, ← Real.exp_add]
  convert Real.exp_zero using 1 <;> congr 1 <;> ring

/-- Actual centered formula, exact boundary split, and the original strict-left
tail. No Fourier-mean or boundary-cancellation premise is added. -/
theorem normalized_boundary_remainder_tendsto_zero
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) (hd : AllowedPrime d) :
    Tendsto (fun t => normalizedError d t - boundarySeries d t) atTop (𝓝 0) := by
  classical
  let G := {j : PrimeErrorZeroOccurrence d | (primeErrorZero d j).re < (7 : ℝ) / 8}
  obtain ⟨hd7, hcop⟩ := allowed_prime_facts hd
  obtain ⟨B, hB, line⟩ := primeErrorPerron_sixteenth_line hNV (d : ℕ) 18480 hd7 hcop
  let C := ‖1 / (2 * (Real.pi : ℂ))‖ * B
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hB
  have hc : Gᶜ = {j : PrimeErrorZeroOccurrence d | (primeErrorZero d j).re = (7 : ℝ) / 8} := by
    ext j
    change (¬ (primeErrorZero d j).re < (7 : ℝ) / 8) ↔ _
    have hright := (primeError_zero_strip_of_seven_eighths hNV d j).2
    constructor
    · intro h
      exact le_antisymm hright (le_of_not_gt h)
    · intro h
      simpa [h]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := eventual_residue_bound_of_strict_locations
    (fun j : G => primeErrorZero d j.1) (fun j : G => coefficient d j.1)
    (θ := (7 : ℝ) / 8) (C := C) (ε := ε / 2) (by norm_num) hC (half_pos hε)
    (fun j => j.2) ((summable_primeError_zero_residue_norm d).subtype G)
  filter_upwards [Real.tendsto_exp_atTop.eventually hsmall,
    eventually_ge_atTop (0 : ℝ)] with t ht ht0
  let x := Real.exp t
  have hx0 : 0 < x := Real.exp_pos t
  have hx1 : 1 ≤ x := by simpa [x] using Real.exp_le_exp.mpr ht0
  let V := VerticalIntegral' (primeErrorPerronIntegrand (d : ℕ) 18480 x) (1 / 16)
  let f := fun j => coefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1)
  have hf : Summable f := summable_occurrence_powers d hx1
  have hv : ‖V‖ ≤ C * x ^ ((1 : ℝ) / 16 - 1) := by
    dsimp only [V]
    rw [verticalIntegral'_eq_height_integral, norm_mul,
      show (1 : ℝ) / 16 - 1 = -(15 / 16) by norm_num]
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left
      (line x hx0).2 (norm_nonneg (1 / (2 * (Real.pi : ℂ))))
  have split := hf.tsum_subtype_add_tsum_subtype_compl G
  rw [hc] at split
  have hformula := primeError_centered_character_formula hNV d hd hx1
  change (primeError (d : ℕ) 18480 x : ℂ) = V + ∑' j, f j at hformula
  rw [← split] at hformula
  have hb : (Real.exp (t / 8) : ℂ) *
      (∑' j : BoundaryOccurrence d, f j.1) = boundarySeries d t := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [f]
    rw [mul_left_comm, exp_boundary_power t _ j.2]
  have he : normalizedError d t - boundarySeries d t =
      (Real.exp (t / 8) : ℂ) * (V + ∑' j : G, f j.1) := by
    rw [normalizedError, Complex.ofReal_mul, hformula, ← hb]
    ring
  rw [dist_zero_right, he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos (t / 8))]
  calc
    Real.exp (t / 8) * ‖V + ∑' j : G, f j.1‖
      ≤ Real.exp (t / 8) * (C * x ^ ((1 : ℝ) / 16 - 1) + ‖∑' j : G, f j.1‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (norm_add_le _ _).trans (add_le_add hv le_rfl)
    _ ≤ Real.exp (t / 8) * ((ε / 2) * x ^ ((7 : ℝ) / 8 - 1)) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = ε / 2 := by
      rw [mul_left_comm, normalization_cancel t, mul_one]
    _ < ε := half_lt_self hε

private theorem normalizedError_intervalIntegrable (d : Nat.Primes) (L : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (normalizedError d) volume 0 L := by
  have he : ContinuousOn (fun t : ℝ => Real.exp t) (Icc 0 L) :=
    Real.continuous_exp.continuousOn
  have hr : ContinuousOn (fun t : ℝ => weightedRamp d (Real.exp t)) (Icc 0 L) := by
    apply (weightedRamp_continuousOn d (u := 1) (v := Real.exp L) zero_lt_one).comp he
    intro t ht
    exact ⟨by simpa using Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
  have hnr : ContinuousOn (fun t : ℝ =>
      Real.exp (t / 8) * primeError (d : ℕ) 18480 (Real.exp t)) (Icc 0 L) := by
    apply (((Real.continuous_exp.comp (continuous_id.div_const 8)).continuousOn.mul hr).div
      he (fun t _ => Real.exp_ne_zero t)).congr
    intro t _
    dsimp [weightedRamp]
    field_simp [Real.exp_ne_zero t]
    <;> ring
  exact (Complex.continuous_ofReal.comp_continuousOn hnr).intervalIntegrable_of_Icc hL

private theorem boundarySeries_continuous (d : Nat.Primes) : Continuous (boundarySeries d) :=
  continuous_series (fun j : BoundaryOccurrence d => coefficient d j.1)
    (fun j : BoundaryOccurrence d => (primeErrorZero d j.1).im)
    ((summable_primeError_zero_residue_norm d).subtype _)

theorem actual_boundary_cesaro (hNV : SevenEighthsNonvanishing) (d : Nat.Primes)
    (hd : AllowedPrime d) (τ : ℝ) :
    Tendsto (fun L : ℝ => (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..L,
      ((Real.exp (t / 8) * primeError (d : ℕ) 18480 (Real.exp t) : ℝ) : ℂ) *
        Complex.exp (-((τ * t : ℝ) : ℂ) * I)) atTop
      (𝓝 (weightedResidue d ((7 : ℂ) / 8 + (τ : ℂ) * I))) := by
  have he := modulated_mean_tendsto_zero
    (fun t => normalizedError d t - boundarySeries d t)
    (fun L hL => (normalizedError_intervalIntegrable d L hL).sub
      ((boundarySeries_continuous d).intervalIntegrable _ _))
    (normalized_boundary_remainder_tendsto_zero hNV d hd) τ
  have hb := actual_boundary_series_cesaro d τ
  have hsum := he.add hb
  simp only [zero_add] at hsum
  have hmean : Tendsto (fun L => mean (fun t => normalizedError d t * wave (-τ) t) L)
      atTop (𝓝 (weightedResidue d ((7 : ℂ) / 8 + (τ : ℂ) * I))) := by
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    have hintE := ((normalizedError_intervalIntegrable d L hL).sub
      ((boundarySeries_continuous d).intervalIntegrable _ _)).mul_continuousOn
        (continuous_wave _).continuousOn
    have hintB := ((boundarySeries_continuous d).mul (continuous_wave (-τ))).intervalIntegrable 0 L
    dsimp [mean]
    rw [← mul_add, ← intervalIntegral.integral_add hintE hintB]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [boundarySeries]
    ring
  have hw (t : ℝ) : wave (-τ) t = Complex.exp (-((τ * t : ℝ) : ℂ) * I) := by
    rw [wave]
    congr 1
    push_cast
    ring
  simpa only [mean, normalizedError, hw] using hmean

open scoped ComplexOrder in
theorem actual_boundary_frequency_posSemidef (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) (hd : AllowedPrime d)
    (hu : ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (-(1 : ℝ) / 8))
    (n : ℕ) (freq : Fin n → ℝ) (hfreq : Function.Injective freq) :
    Matrix.PosSemidef (fun i j : Fin n =>
      (if i = j then (1 : ℂ) else 0) -
        weightedResidue d ((7 : ℂ) / 8 + ((freq i - freq j : ℝ) : ℂ) * I)) := by
  apply frequency_posSemidef (normalizedError d)
    (fun τ => weightedResidue d ((7 : ℂ) / 8 + (τ : ℂ) * I))
    (normalizedError_intervalIntegrable d) (fun t => by simp [normalizedError]) _ _ n freq hfreq
  · filter_upwards [Real.tendsto_exp_atTop.eventually hu] with t ht
    have h := mul_le_mul_of_nonneg_left ht (Real.exp_pos (t / 8)).le
    have hc := normalization_cancel t
    have he : (7 : ℝ) / 8 - 1 = -(1 : ℝ) / 8 := by norm_num
    rw [he] at hc
    rw [hc] at h
    change ((Real.exp (t / 8) * primeError (d : ℕ) 18480 (Real.exp t) : ℝ) : ℂ) ≤ (1 : ℂ)
    exact_mod_cast h
  · intro τ
    have h := actual_boundary_cesaro hNV d hd τ
    have hw (t : ℝ) : wave (-τ) t = Complex.exp (-((τ * t : ℝ) : ℂ) * I) := by
      rw [wave]
      congr 1
      push_cast
      ring
    simpa only [mean, normalizedError, hw] using h

end Zeta23.Step4Compression.Weighted.S2

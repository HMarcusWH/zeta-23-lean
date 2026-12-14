import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Mellin
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual right-zero detector

This lower bound uses the actual zeta zero equation, the full residual Mellin
identity, and its exact prefix cancellation. Weighted Cauchy–Schwarz is applied
only after moving both integrals to the physical tail starting at J + 1.
-/

noncomputable section

open Set MeasureTheory Filter Complex
open scoped Topology

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem energy_eq_integral_tail (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e =
      ∫ x : ℝ in Ioi ((J : ℝ) + 1), residual J o e x ^ 2 / x ^ 2 := by
  have hA : (1 : ℝ) ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hi := energy_integrable J o e hJ heven
  have hit := hi.mono_set (Ioi_subset_Ioi hA)
  have hp : (∫ x in (1 : ℝ)..((J : ℝ) + 1), residual J o e x ^ 2 / x ^ 2) = 0 := by
    calc
      _ = ∫ _x in (1 : ℝ)..((J : ℝ) + 1), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hA
        intro x hx
        dsimp only
        rw [residual_prefix J o e x hx.1.le hx.2]
        simp
      _ = 0 := by simp
  have heq := intervalIntegral.integral_interval_add_Ioi hi hit
  rw [hp, zero_add] at heq
  exact (energy_eq_complete_integral J o e hJ heven).trans heq.symm

theorem residualMellin_eq_integral_tail (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (s : ℂ) (hs : 0 < s.re) :
    residualMellin J o e s =
      ∫ x : ℝ in Ioi ((J : ℝ) + 1),
        (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hA : (1 : ℝ) ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hi := residual_mellin_integrable J o e hJ heven s hs
  have hit := hi.mono_set (Ioi_subset_Ioi hA)
  have hp : (∫ x in (1 : ℝ)..((J : ℝ) + 1),
      (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1)) = 0 := by
    calc
      _ = ∫ _x in (1 : ℝ)..((J : ℝ) + 1), (0 : ℂ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hA
        intro x hx
        dsimp only
        rw [residual_prefix J o e x hx.1.le hx.2]
        simp
      _ = 0 := by simp
  have heq := intervalIntegral.integral_interval_add_Ioi hi hit
  rw [hp, zero_add] at heq
  exact heq.symm

theorem residualMellin_at_actual_right_zero (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (ρ : ℂ)
    (hzero : riemannZeta ρ = 0) (hhalf : 1 / 2 < ρ.re) (hone : ρ.re < 1) :
    residualMellin J o e ρ = 1 / ρ := by
  have hρ0 : 0 < ρ.re := by linarith
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hone; norm_num at hone
  rw [residual_mellin_eq J o e hJ heven ρ hρ0 hρ1, hzero]
  simp

/-- Full weighted Cauchy–Schwarz estimate after the exact prefix cancellation. -/
theorem residualMellin_norm_sq_le_energy (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (s : ℂ) (hs : 1 / 2 < s.re) :
    ‖residualMellin J o e s‖ ^ 2 ≤ energy J o e /
      ((2 * s.re - 1) * ((J : ℝ) + 1) ^ (2 * s.re - 1)) := by
  let A : ℝ := (J : ℝ) + 1
  let K : ℝ := (2 * s.re - 1) * A ^ (2 * s.re - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hσ : 0 < 2 * s.re - 1 := by linarith
  have hK : 0 < K := mul_pos hσ (Real.rpow_pos_of_pos hA _)
  let f : ℝ → ℝ := fun x => residual J o e x / x
  let g : ℝ → ℝ := fun x => x ^ (-s.re)
  have hfm : Measurable f := by dsimp [f]; fun_prop
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hfint : IntegrableOn (fun x => f x ^ 2) (Ioi A) := by
    refine ((energy_integrable J o e hJ heven).mono_set
      (Ioi_subset_Ioi hA1)).congr_fun ?_ measurableSet_Ioi
    intro x _
    dsimp [f]
    rw [div_pow]
  have hgp (x : ℝ) (hx : x ∈ Ioi A) : g x ^ 2 = x ^ (-2 * s.re) := by
    have hx0 : 0 ≤ x := (hA.trans hx).le
    dsimp [g]
    rw [← Real.rpow_mul_natCast hx0]
    congr 1
    push_cast
    ring
  have hgint : IntegrableOn (fun x => g x ^ 2) (Ioi A) := by
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -2 * s.re < -1) hA).congr_fun
      (fun x hx => (hgp x hx).symm) measurableSet_Ioi
  have hfLp : MemLp f 2 (volume.restrict (Ioi A)) :=
    (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr hfint
  have hgLp : MemLp g 2 (volume.restrict (Ioi A)) :=
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr hgint
  have hfval : (∫ x : ℝ in Ioi A, ‖f x‖ ^ 2) = energy J o e := by
    rw [energy_eq_integral_tail J o e hJ heven]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [f, Real.norm_eq_abs, sq_abs, div_pow]
  have hgval : (∫ x : ℝ in Ioi A, ‖g x‖ ^ 2) = K⁻¹ := by
    calc
      _ = ∫ x : ℝ in Ioi A, x ^ (-2 * s.re) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp only [Real.norm_eq_abs, sq_abs]
        exact hgp x hx
      _ = -A ^ (-2 * s.re + 1) / (-2 * s.re + 1) :=
        integral_Ioi_rpow_of_lt (by linarith) hA
      _ = K⁻¹ := by
        simp only [show -2 * s.re + 1 = -(2 * s.re - 1) by ring,
          Real.rpow_neg hA.le]
        dsimp [K]
        have hne : 2 * s.re - 1 ≠ 0 := ne_of_gt hσ
        have hnne : 1 - 2 * s.re ≠ 0 := by linarith
        field_simp [hne, hnne]
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioi A))
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hfval, hgval] at hCS
  have hnorm : ‖residualMellin J o e s‖ ≤
      ∫ x : ℝ in Ioi A, ‖f x‖ * ‖g x‖ := by
    rw [residualMellin_eq_integral_tail J o e hJ heven s (by linarith)]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hA.trans hx
    dsimp only [f, g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      Real.rpow_sub hx0, Real.rpow_one]
    ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hCS) 2
  rw [mul_pow, Real.sq_sqrt (energy_nonneg J o e), Real.sq_sqrt (inv_nonneg.mpr hK.le)] at hsq
  simpa only [K, A, div_eq_mul_inv] using hsq

/-- A08: an actual zero right of 1/2 forces the exact positive power of J + 1. -/
theorem energy_lower_at_actual_right_zero (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (ρ : ℂ)
    (hzero : riemannZeta ρ = 0) (hhalf : 1 / 2 < ρ.re) (hone : ρ.re < 1) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 *
      ((J : ℝ) + 1) ^ (2 * ρ.re - 1) ≤ energy J o e := by
  have h := residualMellin_norm_sq_le_energy J o e hJ heven ρ hhalf
  rw [residualMellin_at_actual_right_zero J o e hJ heven ρ hzero hhalf hone,
    norm_div, norm_one, div_pow, one_pow] at h
  have hK : 0 < (2 * ρ.re - 1) * ((J : ℝ) + 1) ^ (2 * ρ.re - 1) := by
    apply mul_pos (by linarith)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hm := (le_div_iff₀ hK).mp h
  calc
    _ = (1 / ‖ρ‖ ^ 2) *
        ((2 * ρ.re - 1) * ((J : ℝ) + 1) ^ (2 * ρ.re - 1)) := by ring
    _ ≤ _ := hm

theorem right_zero_energy_constant_pos (ρ : ℂ) (hhalf : 1 / 2 < ρ.re) :
    0 < (2 * ρ.re - 1) / ‖ρ‖ ^ 2 := by
  have hρ : ρ ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  exact div_pos (by linarith) (pow_pos (norm_pos_iff.mpr hρ) 2)

theorem dyadic_energy_lower_at_actual_right_zero (n : ℕ) (o e : ℝ) (ρ : ℂ)
    (hzero : riemannZeta ρ = 0) (hhalf : 1 / 2 < ρ.re) (hone : ρ.re < 1) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 *
      (((2 ^ (n + 1) : ℕ) : ℝ) + 1) ^ (2 * ρ.re - 1) ≤ energy (2 ^ (n + 1)) o e := by
  exact energy_lower_at_actual_right_zero (2 ^ (n + 1)) o e (by positivity)
    ((show Even (2 : ℕ) by decide).pow_of_ne_zero (by omega)) ρ hzero hhalf hone

/-- The detector receives every cofinal positive dyadic scale, with fixed parameters. -/
theorem dyadic_energy_tendsto_atTop_of_actual_right_zero (o e : ℝ) (ρ : ℂ)
    (hzero : riemannZeta ρ = 0) (hhalf : 1 / 2 < ρ.re) (hone : ρ.re < 1) :
    Tendsto (fun n : ℕ => energy (2 ^ (n + 1)) o e) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ => (((2 ^ (n + 1) : ℕ) : ℝ) + 1)) atTop atTop := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1))
  have hpower := (tendsto_rpow_atTop (by linarith : 0 < 2 * ρ.re - 1)).comp hbase
  apply tendsto_atTop_mono
    (fun n => dyadic_energy_lower_at_actual_right_zero n o e ρ hzero hhalf hone)
  exact hpower.const_mul_atTop (right_zero_energy_constant_pos ρ hhalf)

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

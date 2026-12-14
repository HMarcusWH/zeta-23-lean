import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ZetaBernoulli
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Full Mellin identity of the actual repaired source

The fractional-part integral is evaluated on the whole half-line, rescaled for
each positive denominator, and summed using the actual reciprocal balance.
The pole product is handled by its punctured limit and the derivative of the
finite source Dirichlet polynomial, never by the totalized value of zeta at 1.
-/

noncomputable section

open Finset Set MeasureTheory Filter Complex
open scoped BigOperators Topology

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

open MellinFoundation

def sourceDirichlet (J : ℕ) (o e : ℝ) (s : ℂ) : ℂ :=
  ∑ d ∈ sourceSupport J, ((repairedWeight J o e d : ℝ) : ℂ) * (d : ℂ) ^ (-s)

def residualMellin (J : ℕ) (o e : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 1, (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1)

theorem bounded_mul_cpow_integrable {P : ℝ → ℝ} {B : ℝ}
    (hP : Measurable P) (hPb : ∀ t, |P t| ≤ B)
    {w : ℂ} (hw : w.re < -1) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (P t : ℂ) * (t : ℂ) ^ w) (Ioi a) := by
  refine ((integrableOn_Ioi_rpow_of_lt hw ha).const_mul B).mono'
    ((Complex.measurable_ofReal.comp hP).mul (measurable_cpow_real w)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans ht)]
  exact mul_le_mul_of_nonneg_right (hPb t) (Real.rpow_nonneg (ha.trans ht).le _)

theorem residual_mellin_integrable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (residual J o e x : ℂ) *
      (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
  exact bounded_mul_cpow_integrable (measurable_residual J o e)
    (residual_abs_le_bound J o e hJ heven) (by simp; linarith) one_pos

theorem ofReal_mul_cpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  conv_rhs => rw [show -s = 1 + (-s - 1) by ring,
    Complex.cpow_add _ _ hx', Complex.cpow_one]

theorem fract_mellin_integrable (a : ℝ) (s : ℂ) (hs : 0 < s.re) {c : ℝ}
    (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => ((Int.fract (x / a) : ℝ) : ℂ) *
      (x : ℂ) ^ (-s - 1)) (Ioi c) := by
  apply bounded_mul_cpow_integrable (P := fun x => Int.fract (x / a)) (B := 1)
  · fun_prop
  · intro x
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp
    linarith
  · exact hc

theorem fract_mellin_one (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (∫ x : ℝ in Ioi 1, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      1 / (s - 1) - riemannZeta s / s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hp := integrableOn_Ioi_cpow_of_lt
    (a := -s - 1) (by simp; linarith : (-s - 1).re < -1) one_pos
  have hb := integrableOn_bounded_mul_cpow measurable_bernoulliOneRight
    abs_bernoulliOneRight_le (by simp; linarith : (-s - 1).re < -1) one_pos
  calc
    _ = ∫ x : ℝ in Ioi 1,
        (bernoulliOneRight x : ℂ) * (x : ℂ) ^ (-s - 1) +
        (1 / 2 : ℂ) * (x : ℂ) ^ (-s - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      unfold bernoulliOneRight
      push_cast
      ring
    _ = zetaBernoulliIntegral s + 1 / (2 * s) := by
      rw [integral_add hb (hp.const_mul _), integral_const_mul,
        integral_Ioi_cpow_of_lt (by simp; linarith : (-s - 1).re < -1) one_pos]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      unfold zetaBernoulliIntegral
      rw [show -s - 1 + 1 = -s by ring]
      field_simp [hs0]
      <;> ring
    _ = _ := by
      rw [zeta_eq_bernoulli hs hs1]
      field_simp [hs0, sub_ne_zero.mpr hs1]
      <;> ring

theorem fract_mellin_scaled_tail (a : ℝ) (ha : 0 < a) (s : ℂ) :
    (∫ x : ℝ in Ioi a, ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (a : ℂ) ^ (-s) *
        ∫ x : ℝ in Ioi 1, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  let F : ℝ → ℂ := fun x => ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
  have hchange := integral_comp_mul_left_Ioi' F 1 ha
  rw [mul_one] at hchange
  change (∫ x : ℝ in Ioi a, F x) = _
  rw [← hchange]
  have hpoint : EqOn (fun x : ℝ => F (a * x))
      (fun x => (a : ℂ) ^ (-s - 1) *
        (((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) (Ioi 1) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    dsimp [F]
    rw [mul_div_cancel_left₀ x ha.ne', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg ha.le (by linarith : 0 ≤ x)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    Complex.real_smul, ← mul_assoc, ofReal_mul_cpow a ha s]

theorem fract_mellin_scaled_prefix (a : ℝ) (ha : 1 ≤ a) (s : ℂ) (hs1 : s ≠ 1) :
    (∫ x in (1 : ℝ)..a, ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (1 / (a : ℂ) - (a : ℂ) ^ (-s)) / (s - 1) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  calc
    _ = ∫ x in (1 : ℝ)..a, (a : ℂ)⁻¹ * (x : ℂ) ^ (-s) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ha
      intro x hx
      dsimp only
      have hx0 : 0 < x := one_pos.trans hx.1
      rw [Int.fract_eq_self.mpr ⟨div_nonneg hx0.le ha0.le,
        (div_lt_one ha0).mpr hx.2⟩, Complex.ofReal_div, div_eq_mul_inv]
      rw [mul_assoc, mul_comm (a : ℂ)⁻¹, ← mul_assoc, ofReal_mul_cpow x hx0 s]
      ring
    _ = (a : ℂ)⁻¹ * (((a : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_cpow (Or.inr ⟨by intro h; apply hs1; linear_combination -h,
          by simp [Set.uIcc_of_le ha]⟩)]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      rw [show -s + 1 = 1 - s by ring]
    _ = _ := by
      have hp : (a : ℂ) ^ (1 - s) = (a : ℂ) * (a : ℂ) ^ (-s) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ haC, Complex.cpow_one]
      rw [hp]
      field_simp
      <;> ring

theorem fract_mellin_scaled (a : ℝ) (ha : 1 ≤ a) (s : ℂ)
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (∫ x : ℝ in Ioi 1, ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      1 / ((a : ℂ) * (s - 1)) - (a : ℂ) ^ (-s) * riemannZeta s / s := by
  have ha0 : 0 < a := one_pos.trans_le ha
  calc
    _ = (∫ x in (1 : ℝ)..a, ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) +
        ∫ x : ℝ in Ioi a, ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) :=
      (intervalIntegral.integral_interval_add_Ioi
        (fract_mellin_integrable a s hs one_pos)
        (fract_mellin_integrable a s hs ha0)).symm
    _ = _ := by
      rw [fract_mellin_scaled_prefix a ha s hs1,
        fract_mellin_scaled_tail a ha0 s, fract_mellin_one s hs hs1]
      simp only [mul_inv_rev, div_eq_mul_inv]
      ring

theorem sourceDirichlet_one_eq_zero (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) : sourceDirichlet J o e 1 = 0 := by
  have hm := congrArg Complex.ofReal (repaired_moment_eq_zero J o e hJ heven)
  push_cast at hm
  simpa only [sourceDirichlet, Complex.cpow_neg_one, div_eq_mul_inv] using hm

theorem sourceDirichlet_differentiable (J : ℕ) (o e : ℝ) :
    Differentiable ℂ (sourceDirichlet J o e) := by
  intro s
  apply DifferentiableAt.fun_sum
  intro d hd
  have hd0 : (d : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.mem_Ioc.mp hd).1.ne'
  exact (differentiableAt_id.neg.const_cpow (Or.inl hd0)).const_mul
    ((repairedWeight J o e d : ℝ) : ℂ)

/-- A06: the transform uses every point of the actual half-line. -/
theorem residual_mellin_eq (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (s : ℂ)
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    residualMellin J o e s =
      (1 - riemannZeta s * sourceDirichlet J o e s) / s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hp := integrableOn_Ioi_cpow_of_lt
    (a := -s - 1) (by simp; linarith : (-s - 1).re < -1) one_pos
  have hi (d : ℕ) : IntegrableOn (fun x : ℝ => ((repairedWeight J o e d : ℝ) : ℂ) *
      (((Int.fract (x / (d : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) (Ioi 1) :=
    (fract_mellin_integrable (d : ℝ) s hs one_pos).const_mul _
  have hm := congrArg Complex.ofReal (repaired_moment_eq_zero J o e hJ heven)
  push_cast at hm
  unfold residualMellin
  calc
    _ = ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) +
        ∑ d ∈ sourceSupport J, ((repairedWeight J o e d : ℝ) : ℂ) *
          (((Int.fract (x / (d : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [residual_eq_fract J o e hJ heven]
      push_cast
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      simp only [mul_inv_rev, div_eq_mul_inv]
      ring
    _ = 1 / s + ∑ d ∈ sourceSupport J, ((repairedWeight J o e d : ℝ) : ℂ) *
        (1 / ((d : ℂ) * (s - 1)) - (d : ℂ) ^ (-s) * riemannZeta s / s) := by
      rw [integral_add hp (integrable_finsetSum _ (fun d _ => hi d)),
        integral_finsetSum _ (fun d _ => hi d),
        integral_Ioi_cpow_of_lt (by simp; linarith : (-s - 1).re < -1) one_pos]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      have hc : -(1 : ℂ) / (-s - 1 + 1) = 1 / s := by ring
      rw [hc]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
      rw [integral_const_mul, fract_mellin_scaled (d : ℝ) hd1 s hs hs1]
      simp only [Complex.ofReal_natCast]
    _ = 1 / s + ∑ d ∈ sourceSupport J,
        ((((repairedWeight J o e d : ℝ) : ℂ) / (d : ℂ)) / (s - 1) -
          (riemannZeta s / s) * (((repairedWeight J o e d : ℝ) : ℂ) * (d : ℂ) ^ (-s))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hm]
      simp only [zero_div, zero_sub, sourceDirichlet]
      ring

/-- The removable product has value W'(1), not the library value ζ(1)W(1). -/
theorem zeta_sourceDirichlet_removable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Tendsto (fun s : ℂ => riemannZeta s * sourceDirichlet J o e s)
      (𝓝[≠] 1) (𝓝 (deriv (sourceDirichlet J o e) 1)) := by
  have hd := (sourceDirichlet_differentiable J o e 1).hasDerivAt.tendsto_slope
  have h := riemannZeta_residue_one.mul hd
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  rw [slope_def_field, sourceDirichlet_one_eq_zero J o e hJ heven, sub_zero]
  field_simp

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

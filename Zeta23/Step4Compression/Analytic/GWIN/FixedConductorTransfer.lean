module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Transfer from a fixed-modulus weighted Chebyshev estimate to the actual
centered integral. The derivative of the logarithmic main term cancels under
partial summation. -/

public section

noncomputable section
open Real Set Filter MeasureTheory
namespace Zeta23.Step4Compression.Analytic.GWIN

/-- This weakening of the fixed-modulus prime number theorem leaves a summable
majorant after partial summation. The exponent 11/20 lies below 3/5. -/
@[expose] def FixedConductorChebyshev (A : ℝ → ℝ) (density : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, |A x - density*x| ≤
    x * exp (-(log x) ^ (11/20 : ℝ)) / (log x)^2

/-- Weaken the standard Vinogradov–Korobov rate to the precise integrable
majorant used here, allowing arbitrary positive conductor-dependent constants. -/
theorem fixed_conductor_chebyshev_of_vinogradov_korobov {A : ℝ → ℝ} {density C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (vk : ∀ᶠ x : ℝ in atTop, |A x - density*x| ≤ C*x*
      exp (-c*((log x)^(3/5:ℝ)/(log (log x))^(1/5:ℝ)))) :
    FixedConductorChebyshev A density := by
  have weaken : ∀ᶠ u : ℝ in atTop, C * exp (-c*(u^(3/5:ℝ)/(log u)^(1/5:ℝ))) ≤
      exp (-u^(11/20:ℝ)) / u^2 := by
    have grow : Tendsto (fun u : ℝ => c*u^(1/25:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc
    have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/20)).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [small,grow.eventually_ge_atTop 4,(tendsto_rpow_atTop
      (by norm_num : (0:ℝ)<11/20)).eventually_ge_atTop (log C), eventually_gt_atTop (1:ℝ)]
      with u hl hg hCu hu
    have h0 : 0 < u := zero_lt_one.trans hu
    have hlog : 0 < log u := log_pos hu
    have hlogu : log u ≤ u^(1/20:ℝ) := by
      simpa only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos (rpow_pos_of_pos h0 _),one_mul] using hl
    have hlog' : log u ≤ u^(11/20:ℝ) :=
      hlogu.trans (rpow_le_rpow_of_exponent_le hu.le (by norm_num))
    have den : (log u)^(1/5:ℝ) ≤ u^(1/100:ℝ) := by
      convert rpow_le_rpow hlog.le hlogu (by norm_num : (0:ℝ)≤1/5) using 1
      rw [← Real.rpow_mul h0.le]
      norm_num
    have lower : u^(59/100:ℝ) ≤ u^(3/5:ℝ)/(log u)^(1/5:ℝ) := by
      apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).mpr
      calc
        _ ≤ u^(59/100:ℝ) * u^(1/100:ℝ) :=
          mul_le_mul_of_nonneg_left den (rpow_pos_of_pos h0 _).le
        _ = _ := by rw [← Real.rpow_add h0]; norm_num
    have major : 4*u^(11/20:ℝ) ≤ c*(u^(3/5:ℝ)/(log u)^(1/5:ℝ)) := by
      calc
        _ ≤ c*u^(1/25:ℝ)*u^(11/20:ℝ) :=
          mul_le_mul_of_nonneg_right hg (rpow_pos_of_pos h0 _).le
        _ = c*u^(59/100:ℝ) := by rw [mul_assoc, ← Real.rpow_add h0]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left lower hc.le
    apply (le_div_iff₀ (sq_pos_of_pos h0)).mpr
    calc
      _ = exp (log C - c*(u^(3/5:ℝ)/(log u)^(1/5:ℝ)) + (log u+log u)) := by
        rw [exp_add,exp_sub,exp_add,exp_log hC,exp_log h0,neg_mul,exp_neg]
        ring
      _ ≤ _ := exp_le_exp.mpr (by linarith only [major,hlog',hCu])
  filter_upwards [vk,tendsto_log_atTop.eventually weaken,eventually_gt_atTop (1:ℝ)] with x hV hW hx
  calc
    _ ≤ _ := hV
    _ = x*(C*exp (-c*((log x)^(3/5:ℝ)/(log (log x))^(1/5:ℝ)))) := by ring
    _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hW (zero_lt_one.trans hx).le

private theorem log_tail_integral {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / (t * (log t)^2)) = (log x)⁻¹ - (log y)⁻¹ := by
  have pos (t : ℝ) (ht : t ∈ Set.uIcc x y) : 1 < t :=
    hx.trans_le ((Set.uIcc_of_le hxy ▸ ht).1)
  have hc : ContinuousOn (fun t : ℝ => 1 / (t * (log t)^2)) (Set.uIcc x y) := by
    refine continuousOn_const.div (continuousOn_id.mul ((continuousOn_id.log ?_).pow 2)) ?_
    · intro t ht; exact ne_of_gt (zero_lt_one.trans (pos t ht))
    · intro t ht; exact mul_ne_zero (ne_of_gt (zero_lt_one.trans (pos t ht)))
        (pow_ne_zero _ (ne_of_gt (Real.log_pos (pos t ht))))
  have hd (t : ℝ) (ht : t ∈ Set.uIcc x y) :
      HasDerivAt (fun z : ℝ => -(log z)⁻¹) (1 / (t * (log t)^2)) t := by
    have ht0 := ne_of_gt (zero_lt_one.trans (pos t ht))
    have hl := ne_of_gt (Real.log_pos (pos t ht))
    convert (((Real.hasDerivAt_log ht0).inv hl).neg) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- Integrating the Chebyshev error costs at most the initial exponential
weight for every upper limit. -/
theorem oscillation_of_fixed_conductor_chebyshev {A R : ℝ → ℝ} {density : ℝ}
    (hA : FixedConductorChebyshev A density)
    (increments : ∀ {x y : ℝ}, 1 < x → x ≤ y →
      R y - R x = ∫ t in x..y, (A t - density*t)/t^2) :
    ∀ᶠ v : ℝ in atTop, ∀ w ≥ v, |R (exp w) - R (exp v)| ≤ exp (-v^(11/20 : ℝ)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp hA
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop X, eventually_ge_atTop (1:ℝ)] with v hV hv w hw
  have hxy := exp_le_exp.mpr hw
  have hx : 1 < exp v := Real.one_lt_exp_iff.mpr (by linarith)
  let B := exp (-v^(11/20 : ℝ))
  have hB : 0 ≤ B := (exp_pos _).le
  have pos (t : ℝ) (ht : t ∈ Set.uIcc (exp v) (exp w)) : 1 < t :=
    hx.trans_le ((Set.uIcc_of_le hxy ▸ ht).1)
  have hc : ContinuousOn (fun t : ℝ => B * (1 / (t * (log t)^2))) (Set.uIcc (exp v) (exp w)) := by
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.mul ((continuousOn_id.log ?_).pow 2)) ?_)
    · intro t ht; exact ne_of_gt (zero_lt_one.trans (pos t ht))
    · intro t ht; exact mul_ne_zero (ne_of_gt (zero_lt_one.trans (pos t ht)))
        (pow_ne_zero _ (ne_of_gt (Real.log_pos (pos t ht))))
  rw [increments hx hxy]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t => (A t - density*t)/t^2)
    hxy (g:=fun t => B * (1 / (t * (log t)^2))) (Filter.Eventually.of_forall fun t ht => by
      have ht0 := zero_lt_one.trans (hx.trans ht.1)
      have hl : v ≤ log t := by
        simpa using Real.log_le_log (exp_pos v) ht.1.le
      have hR := hX t (hV.trans ht.1.le)
      have hE : exp (-(log t)^(11/20:ℝ)) ≤ B := exp_le_exp.mpr
        (neg_le_neg (Real.rpow_le_rpow (by linarith : 0≤v) hl (by norm_num)))
      have hL : 0 < log t := by linarith
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht0)]
      calc
        _ ≤ (t*exp (-(log t)^(11/20:ℝ))/(log t)^2)/t^2 :=
          div_le_div_of_nonneg_right hR (sq_nonneg _)
        _ ≤ (t*B/(log t)^2)/t^2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hE ht0.le
        _ = _ := by field_simp [ht0.ne',hL.ne']) hc.intervalIntegrable
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, log_tail_integral hx hxy,
      Real.log_exp, Real.log_exp] at hi
  apply hi.trans
  calc
    B * (v⁻¹ - w⁻¹) ≤ B * 1 := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact (sub_le_self _ (inv_nonneg.mpr (by linarith))).trans (inv_le_one_of_one_le₀ hv)
    _ = _ := mul_one _

/-- Finite Abel's centered integral evaluated at two real cutoffs. The
logarithmic derivative constant cancels before the comparison is estimated. -/
theorem partial_sum_increments (a : ℕ → ℝ) (density c : ℝ) (R : ℝ → ℝ)
    (centering : ∀ x : ℝ, 1 ≤ x → R x =
      (∫ t in (1:ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) / t^2) - density*log x - c)
    {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    R y - R x = ∫ t in x..y, ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) - density*t)/t^2 := by
  let f (t : ℝ) := (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) / t^2
  have int {h k : ℝ} (hh : 0 < h) (hhk : h ≤ k) : IntervalIntegrable f volume h k := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hhk]
    have hi : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc h k) :=
      (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ne_of_gt (hh.trans_le ht.1)))
    simpa only [f,div_eq_mul_inv,mul_comm] using
      (integrableOn_mul_sum_Icc a (m:=1) hh.le (hi.integrableOn_compact isCompact_Icc))
  have pos (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 < t :=
    (zero_lt_one.trans hx).trans_le ((Set.uIcc_of_le hxy ▸ ht).1)
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc x y) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (pos t ht))
  have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => Real.hasDerivAt_log (ne_of_gt (pos t ht))) hc.intervalIntegrable
  have main : (∫ t in x..y, density * t⁻¹) = density*(log y-log x) := by
    rw [intervalIntegral.integral_const_mul, hlog]
  have rewrite_integral : (∫ t in x..y, ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) - density*t)/t^2) =
      (∫ t in x..y, f t) - (∫ t in x..y, density * t⁻¹) := by
    rw [← intervalIntegral.integral_sub (int (zero_lt_one.trans hx) hxy)
      (hc.intervalIntegrable.const_mul density)]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [f]
    field_simp [ne_of_gt (pos t ht)]
  rw [centering y (hx.le.trans hxy),centering x hx.le,rewrite_integral,main,
    ← intervalIntegral.integral_interval_sub_left (int zero_lt_one (hx.le.trans hxy)) (int zero_lt_one hx.le)]
  dsimp only [f]; ring

end Zeta23.Step4Compression.Analytic.GWIN

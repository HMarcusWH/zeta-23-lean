module

public import Zeta23.Step4Compression.Analytic.Perron.GapPartialFractions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Vanishing of both horizontal integrals in the literal Perron rectangle. -/
public section
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.Perron

/-- At height t the horizontal edge is O(1/|t|), for each fixed x ≥ 1. -/
theorem ramp_horizontal_le (D : ℂ → ℂ) {a b C Q : ℝ} (hab : a≤b) (hb : b≤2)
    (hC : 0≤C) (hQ : 1≤Q) (bound : ∀ s : ℂ, 6≤|s.im| → a≤s.re → s.re≤b →
       ‖D s‖ ≤ C*Real.log (Q*(|s.im|+3))) {x t : ℝ} (hx : 1≤x) (ht : 6≤|t|) :
    ‖∫ u in a..b, rampIntegrand D u x t‖ ≤ (2*x*C*Q)*|b-a|/|t| := by
  have ht0 : 0 < |t| := by linarith
  have hQ0 : 0<Q := by linarith
  have hx0 : 0<x := by linarith
  have hp (u : ℝ) (hu : u∈uIoc a b) : ‖rampIntegrand D u x t‖ ≤ (2*x*C*Q)/|t| := by
    rw [Set.uIoc_of_le hab] at hu
    let s : ℂ := u+t*I
    have him : s.im=t := by simp [s]
    have hre : s.re=u := by simp [s]
    have hnum : ‖(x:ℂ)^(s-1)‖ ≤ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,sub_re,one_re,hre]
      simpa using Real.rpow_le_rpow_of_exponent_le hx (show u-1≤1 by linarith [hu.2])
    have h1 : |t| ≤ ‖s‖ := by simpa [him] using Complex.abs_im_le_norm s
    have h2 : |t| ≤ ‖s-1‖ := by simpa [him] using Complex.abs_im_le_norm (s-1)
    have hden := mul_le_mul h1 h2 ht0.le (norm_nonneg _)
    have hden0 : 0<‖s‖*‖s-1‖ := lt_of_lt_of_le (mul_pos ht0 ht0) hden
    have hD := bound s (by rwa [him]) (by simpa [hre] using hu.1.le) (by simpa [hre] using hu.2)
    rw [him] at hD
    have hlog := Real.log_le_sub_one_of_pos (show 0<Q*(|t|+3) by positivity)
    have hlog' : Real.log (Q*(|t|+3)) ≤ 2*Q*|t| := by
      nlinarith only [hlog,mul_le_mul_of_nonneg_left ht hQ0.le,hQ0]
    change ‖(x:ℂ)^(s-1)*(D s/(s*(s-1)))‖ ≤ _
    rw [norm_mul,norm_div,norm_mul,← mul_div_assoc,div_le_div_iff₀ hden0 ht0]
    have htop := mul_le_mul hnum (hD.trans (mul_le_mul_of_nonneg_left hlog' hC)) (norm_nonneg _) hx0.le
    nlinarith only [mul_le_mul_of_nonneg_right htop ht0.le,
      mul_le_mul_of_nonneg_left hden (show 0≤2*x*C*Q by positivity)]
  simpa only [div_mul_eq_mul_div] using intervalIntegral.norm_integral_le_of_norm_le_const hp

/-- Either orientation of the horizontal height has zero limit along all
positive T tending to infinity. -/
theorem ramp_horizontal_tendsto_zero (D : ℂ → ℂ) {a b C Q : ℝ} (hab : a≤b) (hb : b≤2)
    (hC : 0≤C) (hQ : 1≤Q) (bound : ∀ s : ℂ, 6≤|s.im| → a≤s.re → s.re≤b →
       ‖D s‖ ≤ C*Real.log (Q*(|s.im|+3))) {x ε : ℝ} (hx : 1≤x) (hε : |ε|=1) :
    Tendsto (fun T : ℝ => ∫ u in a..b, rampIntegrand D u x (ε*T)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun T : ℝ => (2*x*C*Q)*|b-a|/T)
  · filter_upwards [eventually_ge_atTop (6:ℝ)] with T hT
    have ht : |ε*T|=T := by rw [abs_mul,hε,one_mul,abs_of_nonneg (by linarith)]
    have h := ramp_horizontal_le D hab hb hC hQ bound hx (t:=ε*T) (by rwa [ht])
    rw [ht] at h
    exact h
  · simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x:=(2*x*C*Q)*|b-a|)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))

end Zeta23.Step4Compression.Analytic.Perron

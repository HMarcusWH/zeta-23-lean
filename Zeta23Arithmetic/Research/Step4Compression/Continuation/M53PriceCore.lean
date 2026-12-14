import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M53: scalar bounds for an explicitly normalized end-period evaluation.
The source-specific hook, denominator and test estimates are inputs to these
scalar bounds. -/
noncomputable section
open Real
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The dual self-test inequality costs the square of the evaluation bound.
The zero-vector case is included. -/
theorem m53_self_test_square (w C : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (h : w ≤ C * sqrt w) : w ≤ C^2 := by
  have hs : (sqrt w)^2 = w := sq_sqrt hw
  have hs0 : 0 ≤ sqrt w := sqrt_nonneg _
  have hh : sqrt w ≤ C := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (show 0 < sqrt w by linarith)
    nlinarith only [hp,hs,h]
  nlinarith only [hs,pow_le_pow_left₀ hs0 hh 2]

/-- Uniform integer hook and common denominator both cost at most exp G.
The raw source input costs exp G in squared norm, not exp(2G). -/
theorem m53_end_period_exponent (w H N G P : ℝ)
    (hw : 0 ≤ w) (hH0 : 0 ≤ H) (hN0 : 0 ≤ N)
    (hH : H ≤ exp G) (hN : N ≤ exp G)
    (h : w ≤ H*N*exp P*exp (G/2)*sqrt w) :
    w ≤ exp (2*P+5*G) := by
  let C := H*N*exp P*exp (G/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsq := m53_self_test_square w C hw hC h
  have hC' : C ≤ exp (P+5*G/2) := calc
    C ≤ exp G*exp G*exp P*exp (G/2) := by dsimp [C]; gcongr
    _ = _ := by rw [← exp_add,← exp_add,← exp_add]; congr 1; ring
  have hh := pow_le_pow_left₀ hC hC' 2
  calc
    w ≤ C^2 := hsq
    _ ≤ (exp (P+5*G/2))^2 := hh
    _ = exp (2*P+5*G) := by rw [← exp_nat_mul]; congr 1; norm_num; ring

/-- A source box bound and logarithm bound suffice to pay the integer hook.
This deliberately leaves source-specific cast and hookNumber joins separate. -/
theorem m53_hook_log_charge (x b ell L h : ℝ)
    (hx : 2 ≤ x) (hb : 0 ≤ b) (hell : 0 ≤ ell) (hellb : ell ≤ b)
    (hL0 : 0 ≤ L) (hL : L ≤ 729*b*x^20) (hlog : log L ≤ 2*ell)
    (hh : log h ≤ 3*L*log L) : log h ≤ x^99*b^2 := by
  have hx0 : 0 ≤ x := by linarith
  have hpow : (4374:ℝ) ≤ x^79 := by
    have hp := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hx 79
    norm_num at hp
    linarith only [hp]
  calc
    log h ≤ 3*L*log L := hh
    _ ≤ 3*L*(2*ell) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 3*(729*b*x^20)*(2*ell) := by gcongr
    _ ≤ 3*(729*b*x^20)*(2*b) := by gcongr
    _ = 4374*(b^2*x^20) := by ring
    _ ≤ x^79*(b^2*x^20) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = x^99*b^2 := by ring

/-- After hook and denominator are paid, the squared coefficient norm
uses x, not the rebased x1. -/
theorem m53_price_three (x b : ℝ) (hx : 2≤x) :
    2*(x^200*b^2)+5*(x^99*b^2) ≤ 3*x^200*b^2 := by
  have hx0 : 0≤x := by linarith
  have hp : (5:ℝ)≤x^101 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hx 101
    norm_num at h
    linarith only [h]
  have hh := mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg hx0 99) (sq_nonneg b))
  have he : x^101*(x^99*b^2)=x^200*b^2 := by ring
  rw [he] at hh
  linarith only [hh]

/-- Projection surcharge and square-cost bound are both paid in the
same per-complement-row price. -/
theorem m53_price_four (x b g : ℝ) (hx : 2≤x) (hb : 1000≤b)
    (hg : g≤240*b) : x^99+3*x^200*b^2+g≤4*x^200*b^2 := by
  have hx0 : 0≤x := by linarith
  have hb0 : 0≤b := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx200 : 1≤x^200 := one_le_pow₀ hx1
  have hx99 : x^99≤x^200 := by
    calc
      x^99 = x^99*1 := by ring
      _ ≤ x^99*x^101 := mul_le_mul_of_nonneg_left (one_le_pow₀ hx1) (pow_nonneg hx0 _)
      _ = x^200 := by ring
  have hb2 : 1+240*b≤b^2 := by nlinarith [mul_nonneg (show 0≤b-1000 by linarith) hb0]
  have hscale : 1*(240*b) ≤ x^200*(240*b) :=
    mul_le_mul_of_nonneg_right hx200 (by positivity)
  have hg' : g ≤ x^200*(240*b) := hg.trans (by simpa only [one_mul] using hscale)
  have htotal : x^99+g ≤ x^200*b^2 := calc
    _ ≤ x^200+x^200*(240*b) := add_le_add hx99 hg'
    _ = x^200*(1+240*b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb2 (pow_nonneg hx0 _)
  calc
    _ = (x^99+g)+3*(x^200*b^2) := by ring
    _ ≤ x^200*b^2+3*(x^200*b^2) := add_le_add htotal le_rfl
    _ = _ := by ring

/-- Subcubic complement price, expressed without real fractional powers.
The actual scale supplies x^400≤sqrt b (equivalently x^800≤b). -/
theorem m53_price_subcubic (x b : ℝ) (hx : 0≤x) (hb : 256≤b)
    (hscale : x^400≤sqrt b) : 4*x^200*b^2≤b^2*sqrt b := by
  have hb0 : 0≤b := by linarith
  have hs : (sqrt b)^2=b := sq_sqrt hb0
  have hs0 := sqrt_nonneg b
  have hs16 : 16≤sqrt b := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<16+sqrt b by linarith)
    nlinarith only [hh,hs,hb]
  have h := mul_le_mul_of_nonneg_left hscale (show (0:ℝ)≤16 by norm_num)
  have h' := mul_le_mul_of_nonneg_right hs16 hs0
  have hsq : (4*x^200)^2≤(sqrt b)^2 := by
    rw [hs]
    calc
      _ = 16*x^400 := by ring
      _ ≤ 16*sqrt b := h
      _ ≤ b := by nlinarith only [h',hs]
  have hh : 4*x^200≤sqrt b := by
    exact (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (pow_nonneg hx 200)) hs0
      (by decide : (2 : ℕ) ≠ 0)).mp hsq
  calc
    _ = b^2*(4*x^200) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg b)

end Zeta23Arithmetic.Research.Step4Compression.Continuation

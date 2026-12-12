import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mathlib-only scalar slice. Same 104 quartic rank loss and M23 cost.
The extra source bound b≤L (already used in M25 exact long) reduces the
old worst-case 12 coefficient to 23/2, even at quarter complement price.
Uncompiled candidate; no arithmetic supplier assumed. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Uniform improved worst-case budget, using the old quarter-price
interface. No nonnegativity of the main height or remainder is assumed. -/
theorem m49_budget_eleven_half (b ell c d n k q L H δ B : ℝ)
    (hb : 1000≤b) (hd : 0<d) (hc : c≤2*d) (hell : 64≤ell)
    (hB : 0≤B) (hL : b≤L) (hLB : L=ell*B) (hdim : n+k=d) (hk0 : 0≤k)
    (hk : k*b^4≤104*d) (hq : q*c≤(80/19:ℝ)*d*ell+c)
    (hδ : δ≤q*c*B) (hH : |H|≤b^3) :
    (2*d+n)*L+2*δ+k*(b^3/4-H)≤(23/2:ℝ)*n*L := by
  have hb0 : 0≤b := by linarith
  have hL0 : 0≤L := by linarith
  have hb4 : (104000:ℝ)≤b^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at h
    linarith
  have hkfrac : k≤d/1000 := by
    have h := mul_le_mul_of_nonneg_left hb4 hk0
    linarith only [h,hk]
  have hn : (999/1000:ℝ)*d≤n := by linarith
  have hnd : n≤d := by linarith
  have h64 : 64*B≤L := by rw [hLB]; exact mul_le_mul_of_nonneg_right hell hB
  have hqmul := mul_le_mul_of_nonneg_right hq hB
  have hcmul := mul_le_mul_of_nonneg_right hc hB
  have h64mul := mul_le_mul_of_nonneg_left h64 hd.le
  have hLeq := congrArg (fun x : ℝ=>d*x) hLB
  have hδ2 : 2*δ≤((160/19:ℝ)+1/16)*d*L := by
    nlinarith only [hδ,hqmul,hcmul,h64mul,hLeq]
  have hk3 : k*b^3≤(104/1000:ℝ)*d := by
    have h := mul_le_mul_of_nonneg_right hb (show 0≤k*b^3 by positivity)
    have he : b*(k*b^3)=k*b^4 := by ring
    rw [he] at h
    linarith only [h,hk]
  have hHneg : -H≤b^3 := (neg_le_abs H).trans hH
  have hp := mul_le_mul_of_nonneg_left hHneg hk0
  have hbL : (1000:ℝ)≤L := hb.trans hL
  have hdL := mul_le_mul_of_nonneg_left hbL hd.le
  have hcompl : k*(b^3/4-H)≤(1/1000:ℝ)*d*L := by
    nlinarith only [hp,hk3,hdL,hd]
  have hnL := mul_le_mul_of_nonneg_right hn hL0
  have hndL := mul_le_mul_of_nonneg_right hnd hL0
  have hnon : 0≤d*L := by positivity
  nlinarith only [hδ2,hcompl,hnL,hndL,hnon]

/-- Literal paired lower and prefix price imply the fixed-family remainder
bound. The index is charged exactly twice, not four times. -/
theorem m49_scalar_cancel (d n k H L mr V δ cost : ℝ)
    (hdim : n+k=d) (hn : 0<n) (hV : V=n*(H-mr+L))
    (hl : d*(H-2*L)≤V+2*δ+cost)
    (hbudget : (2*d+n)*L+2*δ+cost-k*H≤(23/2:ℝ)*n*L) :
    mr≤(23/2:ℝ)*L := by
  apply (mul_le_mul_iff_right₀ hn).mp
  nlinarith only [hdim,congrArg (fun x : ℝ=>x*H) hdim,hV,hl,hbudget]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

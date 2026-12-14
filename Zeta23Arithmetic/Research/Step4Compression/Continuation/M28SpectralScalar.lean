import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M28 scalar candidates.  Uncompiled, no supplier admission. -/
noncomputable section
open Real Finset InnerProductSpace
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Columnwise Gram-charge inequality in the actual Euclidean frame.
This is the elementary bound needed after the polar partial isometry. -/
theorem m28_column_charge {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : ι → V) (h : ∀ i, ‖u i‖ ≤ 1) :
    (∑ i, (⟪u i,v i⟫_ℂ).re) ≤ ∑ i, ‖v i‖ := by
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ ‖⟪u i,v i⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖u i‖*‖v i‖ := norm_inner_le_norm _ _
    _ ≤ 1*‖v i‖ := mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
    _ = _ := one_mul _

/-- With one Gram charge and the actual M24 ramification charge,
the strict-low half-threshold tail has at most 81 e d dimensions. -/
theorem m28_half_tail_scalar (a d t e x : ℝ)
    (ha : 0<a) (hd : 0<d) (ht : 0≤t) (he : 0≤e)
    (hlo : a*(t-Real.sqrt (19*e*d*t)-(1001/1000:ℝ)*e*d)≤x)
    (hhi : x≤a*(t/2)) : t≤81*e*d := by
  have hy : Real.sqrt (19*e*d*t)≤t/4+19*e*d := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (t/4-19*e*d)]⟩
  have h := (mul_le_mul_iff_of_pos_left ha).mp (hlo.trans hhi)
  nlinarith only [h,hy,mul_nonneg he hd.le]

/-- Preserve the M24 selected-set budget without reselecting the family. -/
theorem m28_same_family_limits (b ell c d q n : ℝ)
    (hb : 1000≤b) (hc : 0<c) (hd : 0<d) (hc2 : c≤2*d)
    (hell : 64≤ell) (hlog : ell=Real.log b)
    (hq : q*c≤(80/19:ℝ)*d*ell+c)
    (hn : (1-104/b^4)*d≤n) :
    q≤Real.log (1/(1/b^4))/(c/(2*d)) ∧
    d-103*d/b^4-(1/b^4)*d≤n := by
  have hb0 : 0<b := by linarith
  have hdl : 64*d≤d*ell := by nlinarith [mul_le_mul_of_nonneg_left hell hd.le]
  have hqc : q*c≤8*d*ell := by nlinarith only [hq,hc2,hdl,hd.le]
  have hlog' : Real.log (1/(1/b^4))=4*ell := by
    have heq : (1:ℝ)/(1/b^4)=b^4 := by field_simp [hb0.ne'] <;> ring
    rw [heq,Real.log_pow,hlog] <;> norm_num
  have hq' : q≤(8*d*ell)/c := (le_div_iff₀ hc).mpr hqc
  have hformula : (8*d*ell)/c=Real.log (1/(1/b^4))/(c/(2*d)) := by
    rw [hlog']; field_simp [hc.ne',hd.ne'] <;> ring
  refine ⟨hq'.trans_eq hformula,?_⟩
  have heq : d-103*d/b^4-(1/b^4)*d=(1-104/b^4)*d := by ring
  rwa [heq]

/-- The JOINT DEFECT tolerance is paid with kmax, not the actual k.  A
relaxed O(b^-2) spectral tail cannot be substituted into this estimate. -/
theorem m28_joint_tolerance_budget (b ell c d q L H budget : ℝ)
    (hb : 1000≤b) (hd : 0<d) (hc2 : c≤2*d)
    (hell : 64≤ell) (hL : 1≤L) (hbudget : 0≤budget)
    (hLdef : L=ell*budget) (hH : |H|≤b^3)
    (hq : q*c≤(80/19:ℝ)*d*ell+c) :
    (103*d/b^4+(1/b^4)*d)*max (ell*L+b^3/4-H-L) 0 +
      2*q*c*budget≤d*(ell*L-3*L) := by
  have hb0 : 0<b := by linarith
  have hL0 : 0≤L := by linarith
  have hell0 : 0≤ell := by linarith
  have hb4 : (10400:ℝ)≤b^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at h
    linarith
  let r : ℝ := 104*d/b^4
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hsmall : (104:ℝ)/b^4≤1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hr : r≤d/100 := by
    calc
      r = ((104 : ℝ) / b^4) * d := by dsimp [r]; ring
      _ ≤ (1/100) * d := mul_le_mul_of_nonneg_right hsmall hd.le
      _ = d/100 := by ring
  have hcoarse : r*(5*b^3/4)≤d*L := by
    have hratio : (130:ℝ)/b≤1 := (div_le_iff₀ hb0).mpr (by linarith)
    have heq : r*(5*b^3/4)=130/b*d := by
      dsimp [r]; field_simp [hb0.ne'] <;> ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hratio hd.le).trans (by
      simpa using mul_le_mul_of_nonneg_left hL hd.le)
  have hmax : max (ell*L+b^3/4-H-L) 0≤ell*L+5*b^3/4 := by
    apply max_le
    · linarith [(neg_le_abs H).trans hH]
    · positivity
  have hrcost : r*max (ell*L+b^3/4-H-L) 0≤(d/100)*(ell*L)+d*L := calc
    _ ≤ r*(ell*L+5*b^3/4) := mul_le_mul_of_nonneg_left hmax hr0
    _ = r*(ell*L)+r*(5*b^3/4) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hr (mul_nonneg hell0 hL0)) hcoarse
  have hb64 : 64*budget≤L := by rw [hLdef]; exact mul_le_mul_of_nonneg_right hell hbudget
  have hqmul := mul_le_mul_of_nonneg_right hq hbudget
  have hcmul := mul_le_mul_of_nonneg_right hc2 hbudget
  have hdmul := mul_le_mul_of_nonneg_left hb64 hd.le
  have hLeq := congrArg (fun x : ℝ=>d*x) hLdef
  have hcost : 2*q*c*budget≤9*d*L := by
    nlinarith only [hqmul,hcmul,hdmul,hLeq,mul_nonneg hd.le hL0]
  have hfinal : (d/100)*(ell*L)+10*d*L≤d*(ell*L-3*L) := by
    have hh := mul_le_mul_of_nonneg_right (show ell/100+10≤ell-3 by linarith)
      (mul_nonneg hd.le hL0)
    nlinarith only [hh]
  have heq : 103*d/b^4+(1/b^4)*d=r := by dsimp [r]; ring
  rw [heq]
  linarith only [hrcost,hcost,hfinal]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

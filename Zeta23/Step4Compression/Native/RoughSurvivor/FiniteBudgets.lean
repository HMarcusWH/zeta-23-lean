import Mathlib

noncomputable section
open scoped BigOperators
namespace Zeta23.Step4Compression.Native.RoughSurvivor

/-- The survivor product is exactly the positive part of the signed square
minus the unsigned discrepancy square. No cancellation is assumed. -/
theorem opposed_product_identity (e o : ℝ) :
    4*max e 0*max (-o) 0=max ((max (e-o) 0)^2-(e+o)^2) 0 := by
  by_cases he : 0 ≤ e
  · by_cases ho : o ≤ 0
    · have hdiff : 0 ≤ e-o := by linarith
      have hsq : 0 ≤ (e-o)^2-(e+o)^2 := by
        nlinarith only [mul_nonneg he (neg_nonneg.mpr ho)]
      rw [max_eq_left he, max_eq_left (neg_nonneg.mpr ho),
        max_eq_left hdiff,max_eq_left hsq]
      ring
    · have ho' : 0 ≤ o := le_of_lt (lt_of_not_ge ho)
      rw [max_eq_left he,max_eq_right (neg_nonpos.mpr ho'),mul_zero]
      by_cases h : 0 ≤ e-o
      · rw [max_eq_left h, max_eq_right (show (e-o)^2-(e+o)^2 ≤ 0 by
          nlinarith only [mul_nonneg he ho'])]
      · rw [max_eq_right (le_of_not_ge h), max_eq_right (show (0:ℝ)^2-(e+o)^2 ≤ 0 by
          nlinarith only [sq_nonneg (e+o)])]
  · have he' : e ≤ 0 := le_of_not_ge he
    rw [max_eq_right he',mul_zero,zero_mul]
    by_cases h : 0 ≤ e-o
    · have ho : o ≤ 0 := by linarith
      rw [max_eq_left h, max_eq_right (show (e-o)^2-(e+o)^2 ≤ 0 by
        nlinarith only [mul_nonneg (neg_nonneg.mpr he') (neg_nonneg.mpr ho)])]
    · rw [max_eq_right (le_of_not_ge h), max_eq_right (show (0:ℝ)^2-(e+o)^2 ≤ 0 by
        nlinarith only [sq_nonneg (e+o)])]

theorem positive_part_lipschitz (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [max_eq_left hx,max_eq_left hy]
  · rw [max_eq_left hx,max_eq_right (le_of_not_ge hy),sub_zero,abs_of_nonneg hx]
    linarith [le_abs_self (x-y)]
  · rw [max_eq_right (le_of_not_ge hx),max_eq_left hy,zero_sub,abs_neg,abs_of_nonneg hy]
    linarith [neg_abs_le (x-y)]
  · simp [max_eq_right (le_of_not_ge hx),max_eq_right (le_of_not_ge hy)]

/-- Retain the actual signed removed charge, not just its cardinality. -/
theorem signed_removal_cost (f r g N : ℝ)
    (h : r=f-g) (hf : |f| ≤ N) (hr : |r| ≤ N) :
    |(max f 0)^2-(max r 0)^2| ≤ 2*N* |g| := by
  have hN : 0 ≤ N := (abs_nonneg f).trans hf
  have hf' : max f 0 ≤ N := max_le ((le_abs_self f).trans hf) hN
  have hr' : max r 0 ≤ N := max_le ((le_abs_self r).trans hr) hN
  have hs : 0 ≤ max f 0+max r 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hd := positive_part_lipschitz f r
  rw [show f-r=g by linarith] at hd
  calc
    _ = |max f 0-max r 0| * (max f 0+max r 0) := by
      rw [show (max f 0)^2-(max r 0)^2=(max f 0-max r 0)*(max f 0+max r 0) by ring,
        abs_mul,abs_of_nonneg hs]
    _ ≤ |g| * (2*N) :=
      mul_le_mul hd (by linarith) hs (abs_nonneg _)
    _ = _ := by ring

/-- The full finite E_s <= P_s + U + R budget with one common cell set
and one nonnegative weight per cell. All discarded charges are retained. -/
theorem survivor_energy_budget (s : Finset ℕ) (w f r g D N : ℕ→ℝ)
    (hw : ∀ i∈s,0 ≤ w i) (h : ∀ i∈s,r i=f i-g i)
    (hf : ∀ i∈s,|f i| ≤ N i) (hr : ∀ i∈s,|r i| ≤ N i) :
    (∑ i ∈ s,w i*(max (f i) 0)^2) ≤
      (∑ i ∈ s,w i*max ((max (r i) 0)^2-(D i)^2) 0)+
      (∑ i ∈ s,w i*(D i)^2)+∑ i ∈ s,2*w i*N i* |g i| := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hcost := (le_abs_self ((max (f i) 0)^2-(max (r i) 0)^2)).trans
    (signed_removal_cost _ _ _ _ (h i hi) (hf i hi) (hr i hi))
  have hbr := le_max_left ((max (r i) 0)^2-(D i)^2) (0:ℝ)
  have hb : (max (f i) 0)^2 ≤
      max ((max (r i) 0)^2-(D i)^2) 0+(D i)^2+2*N i* |g i| := by
    linarith only [hcost,hbr]
  have hh := mul_le_mul_of_nonneg_left hb (hw i hi)
  convert hh using 1 <;> ring

end Zeta23.Step4Compression.Native.RoughSurvivor

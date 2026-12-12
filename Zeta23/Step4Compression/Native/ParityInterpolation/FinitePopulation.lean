import Mathlib

noncomputable section
open scoped BigOperators
open Finset
namespace Zeta23.Step4Compression.Native.ParityInterpolation

/-- Exact squarefree divisor expansion, on the finite set of distinct
prime factors of a label. Specialize s to n.primeFactors for z^omega(n).
No estimates on signed sums are included in this identity. -/
theorem factor_count_divisor_expansion (s : Finset ℕ) (z : ℝ) :
    z^s.card=∑ t ∈ s.powerset,(z-1)^t.card := by
  classical
  calc
    _ = ∏ i ∈ s,((z-1)+(1:ℝ)) := by simp
    _ = ∑ t ∈ s.powerset,(∏ i ∈ t,(z-1))*(∏ i ∈ s\t,(1:ℝ)) := by
      rw [Finset.prod_add]
    _ = _ := by simp

/-- Exact finite partition/count-square bound used in the absolute
discarded-population upper. Empty cells cause no problem. -/
theorem partition_count_square (s : Finset ℕ) (a : ℕ→ℝ)
    (h : ∀ i∈s,0≤a i) :
    (∑ i ∈ s,(a i)^2)≤(∑ i ∈ s,a i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hai := h i (Finset.mem_insert_self _ _)
    have hs : ∀ k∈s,0≤a k := fun k hk=>h k (Finset.mem_insert_of_mem hk)
    have hsum : 0≤∑ k ∈ s,a k := Finset.sum_nonneg hs
    nlinarith only [ih hs,mul_nonneg hai hsum]

/-- Fixed finite harmonic price, by telescoping the exact logarithmic
inequality 1/k <= log(k/(k-1)). Useful for S5.P04 without a positive-power
cofactor cardinality estimate. -/
theorem harmonic_from_two_le_log (K : ℕ) (hK : 1≤K) :
    (∑ k ∈ Icc 2 K,(1:ℝ)/k)≤Real.log K := by
  induction K with
  | zero => omega
  | succ n ih =>
    by_cases hn : 1≤n
    · have hset : Icc 2 (n+1)=insert (n+1) (Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      have hnot : n+1∉Icc 2 n := by simp
      have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hn1 : 0<((n+1:ℕ):ℝ) := by positivity
      have hh := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn0)
      rw [Real.log_div hn1.ne' hn0.ne'] at hh
      have he : 1-(((n+1:ℕ):ℝ)/(n:ℝ))⁻¹=1/((n+1:ℕ):ℝ) := by
        field_simp [hn0.ne',hn1.ne']
        push_cast
        ring
      rw [he] at hh
      rw [hset,Finset.sum_insert hnot]
      linarith only [hh,ih hn]
    · have hz : n=0 := by omega
      subst n
      simp

end Zeta23.Step4Compression.Native.ParityInterpolation

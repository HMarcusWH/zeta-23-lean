import Zeta23.Step4Compression.Native.RoughSurvivor.ActualMasks

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Finset
open Zeta23.Step4Compression.Native.RoughSurvivor
namespace Zeta23.Step4Compression.Native.SignedPair

/-- Genuine Möbius divisor sum: the gcd indicator uses the exact arithmetic
function and all common divisors, not a synthetic sign approximation. -/
theorem mobius_common_divisor_indicator (N u v : ℕ) (hu : 0<u) (hN : u≤N) :
    (∑ r ∈ range (N+1),if r∣u∧r∣v then (ArithmeticFunction.moebius r:ℝ) else 0)=
      if Nat.Coprime u v then 1 else 0 := by
  classical
  have hg : Nat.gcd u v≠0 := by
    intro hh
    have hd := Nat.gcd_dvd_left u v
    rw [hh] at hd
    exact hu.ne' (by simpa using hd)
  have hset : (range (N+1)).filter (fun r=>r∣u∧r∣v)=(Nat.gcd u v).divisors := by
    ext r
    simp only [mem_filter,mem_range,Nat.mem_divisors]
    constructor
    · intro hr
      exact ⟨Nat.dvd_gcd hr.2.1 hr.2.2,hg⟩
    · intro hr
      have hru := dvd_trans hr.1 (Nat.gcd_dvd_left u v)
      exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hu hru).trans hN),
        hru,dvd_trans hr.1 (Nat.gcd_dvd_right u v)⟩
  rw [← Finset.sum_filter,hset]
  have hh := congrArg (fun f : ArithmeticFunction ℤ=>f (Nat.gcd u v))
    ArithmeticFunction.moebius_mul_coe_zeta
  change (ArithmeticFunction.moebius * (ArithmeticFunction.zeta:ArithmeticFunction ℤ))
    (Nat.gcd u v)=(1:ArithmeticFunction ℤ) (Nat.gcd u v) at hh
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
  by_cases hc : Nat.Coprime u v
  · have he : Nat.gcd u v=1 := hc
    rw [if_pos he] at hh
    rw [if_pos hc]
    exact_mod_cast hh
  · have he : Nat.gcd u v≠1 := hc
    rw [if_neg he] at hh
    rw [if_neg hc]
    exact_mod_cast hh

/-- The complete ordered coprime-pair square has an exact signed
inclusion-exclusion expansion on the same finite cell. -/
theorem coprime_pair_mobius_expansion (s : Finset ℕ) (N : ℕ) (f : ℕ→ℝ)
    (h : ∀ n∈s,0<n∧n≤N) :
    (∑ u ∈ s,∑ v ∈ s,if Nat.Coprime u v then f u*f v else 0)=
      ∑ r ∈ range (N+1),(ArithmeticFunction.moebius r:ℝ)*
        (∑ u ∈ s.filter (fun u=>r∣u),f u)^2 := by
  classical
  calc
    _ = ∑ u ∈ s,∑ v ∈ s,∑ r ∈ range (N+1),
        if r∣u∧r∣v then (ArithmeticFunction.moebius r:ℝ)*(f u*f v) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have hh := mobius_common_divisor_indicator N u v (h u hu).1 (h u hu).2
      have he : (∑ r ∈ range (N+1),
        if r∣u∧r∣v then (ArithmeticFunction.moebius r:ℝ)*(f u*f v) else 0)=
          (∑ r ∈ range (N+1),if r∣u∧r∣v then (ArithmeticFunction.moebius r:ℝ) else 0)*
          (f u*f v) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r hr
        split_ifs <;> simp
      rw [he,hh]
      split_ifs <;> simp
    _ = ∑ u ∈ s,∑ r ∈ range (N+1),∑ v ∈ s,
        if r∣u∧r∣v then (ArithmeticFunction.moebius r:ℝ)*(f u*f v) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.sum_comm
    _ = ∑ r ∈ range (N+1),∑ u ∈ s,∑ v ∈ s,
        if r∣u∧r∣v then (ArithmeticFunction.moebius r:ℝ)*(f u*f v) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have he : (∑ u ∈ s.filter (fun u=>r∣u),f u)=
          ∑ u ∈ s,if r∣u then f u else 0 := by
        rw [Finset.sum_filter]
      simp only [he,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hru : r∣u <;> by_cases hrv : r∣v <;>
        simp [hru,hrv,mul_assoc,mul_left_comm,mul_comm]

/-- Actual primitive product weights, including ordered factorization
multiplicity. A divisor-count estimate of the weights alone is not
a bound on this signed sum. -/
theorem primitive_pair_product_grouping (s : Finset ℕ) (N y : ℕ)
    (h : ∀ n∈s,n≤N) :
    (∑ u ∈ s,∑ v ∈ s,if Nat.Coprime u v then roughMobius y u*roughMobius y v else 0)=
      ∑ z ∈ range (N*N+1),roughMobius y z*
        ∑ u ∈ s,∑ v ∈ s,if Nat.Coprime u v∧u*v=z then (1:ℝ) else 0 := by
  classical
  calc
    _ = ∑ u ∈ s,∑ v ∈ s,∑ z ∈ range (N*N+1),
        if Nat.Coprime u v∧u*v=z then roughMobius y z else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hc : Nat.Coprime u v
      · have hm : u*v∈range (N*N+1) :=
          mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul (h u hu) (h v hv)))
        rw [if_pos hc,← rough_mobius_mul_of_coprime y u v hc]
        symm
        calc
          _ = (if Nat.Coprime u v∧u*v=u*v then roughMobius y (u*v) else 0) := by
            apply Finset.sum_eq_single (u*v)
            · intro z hz hne
              simp [hc,Ne.symm hne]
            · intro hnot
              exact False.elim (hnot hm)
          _ = _ := by simp [hc]
      · simp [hc]
    _ = ∑ u ∈ s,∑ z ∈ range (N*N+1),∑ v ∈ s,
        if Nat.Coprime u v∧u*v=z then roughMobius y z else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.sum_comm
    _ = ∑ z ∈ range (N*N+1),∑ u ∈ s,∑ v ∈ s,
        if Nat.Coprime u v∧u*v=z then roughMobius y z else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      split_ifs <;> simp

end Zeta23.Step4Compression.Native.SignedPair

import Mathlib

noncomputable section
open scoped BigOperators
open Finset
namespace Zeta23.Step4Compression.Native.SignedPair

/-- Exact GCD partition on the actual finite set of positive labels.
Ordered pairs and the diagonal are retained. Arbitrary signs are allowed.
The more refined inclusion-exclusion and asymptotic saving are separate. -/
theorem signed_gcd_partition (s : Finset ℕ) (N : ℕ) (f : ℕ→ℝ)
    (h : ∀ n∈s,0<n ∧ n≤N) :
    (∑ d ∈ range (N+1),∑ n ∈ s,∑ m ∈ s,
      if Nat.gcd n m=d then f n*f m else 0)=(∑ n ∈ s,f n)^2 := by
  classical
  calc
    _ = ∑ n ∈ s,∑ d ∈ range (N+1),∑ m ∈ s,
        if Nat.gcd n m=d then f n*f m else 0 := Finset.sum_comm
    _ = ∑ n ∈ s,∑ m ∈ s,∑ d ∈ range (N+1),
        if Nat.gcd n m=d then f n*f m else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact Finset.sum_comm
    _ = ∑ n ∈ s,∑ m ∈ s,f n*f m := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      have hg : Nat.gcd n m ∈ range (N+1) :=
        mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (h n hn).1
          (Nat.gcd_dvd_left n m)).trans (h n hn).2))
      simp [Finset.sum_ite_eq',hg]
    _ = _ := by rw [pow_two,Finset.sum_mul]; apply Finset.sum_congr rfl
                intro n hn; rw [Finset.mul_sum]

/-- The actual prime-divisor roughness mask factors exactly under a
product; this is the support part of N10, not its signed inversion. -/
theorem rough_product_iff (y m n : ℕ) :
    (∀ p : ℕ,p.Prime → p∣m*n → y<p) ↔
      (∀ p : ℕ,p.Prime → p∣m → y<p) ∧
      (∀ p : ℕ,p.Prime → p∣n → y<p) := by
  constructor
  · intro h
    exact ⟨fun p hp hd=>h p hp (dvd_mul_of_dvd_left hd n),
      fun p hp hd=>h p hp (dvd_mul_of_dvd_right hd m)⟩
  · rintro ⟨hm,hn⟩ p hp hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact hm p hp h
    · exact hn p hp h

end Zeta23.Step4Compression.Native.SignedPair

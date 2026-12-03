import Mathlib.Tactic.Ring
import Zeta23.FromPNTPlus.Mertens

/-!
# Finite von Mangoldt sawtooth identities

The discrete factorial and high-tail terms of ST2–ST3 in
`RH_Strategic_Birds_Eye_One_Cofactor_Sawtooth_2026-12-02.md`.
These identities use finite positive-integer sums. The continuum term,
improper harmonic-tail selector and signed covariance estimate are separate.
-/

noncomputable section

open Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23.Step4Compression.Native.DirectSampling

private theorem sum_fract_eq (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ s, Λ n * Int.fract (x / (n : ℝ))) =
      x * (∑ n ∈ s, Λ n / (n : ℝ)) -
      (∑ n ∈ s, Λ n * (⌊x / (n : ℝ)⌋₊ : ℝ)) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [Int.fract, ← natCast_floor_eq_intCast_floor (div_nonneg hx (Nat.cast_nonneg n))]
  ring

/-- The discrete part of the complete ST2 comparison, also at noninteger endpoints. -/
theorem factorial_sawtooth {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Int.fract (x / (n : ℝ))) =
      x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n : ℝ)) -
      Real.log ((Nat.floor x).factorial : ℝ) := by
  rw [sum_fract_eq _ hx, ← Mertens.sum_log_eq_sum_mangoldt,
    Mertens.sum_log_eq_log_factorial]

private theorem sum_tail_floor (y N : ℕ) :
    (∑ n ∈ Ioc y N, Λ n * (↑(N / n) : ℝ)) =
      ∑ j ∈ Ioc 0 (N / (y + 1)), ∑ n ∈ Ioc y (N / j), Λ n := by
  let f : ArithmeticFunction ℝ := ⟨fun n => if y < n then Λ n else 0, by simp⟩
  have mask (m : ℕ) (g : ℕ → ℝ) :
      (∑ n ∈ Ioc 0 m, f n * g n) = ∑ n ∈ Ioc y m, Λ n * g n := by
    change (∑ n ∈ Ioc 0 m, (if y < n then Λ n else 0) * g n) =
      ∑ n ∈ Ioc y m, Λ n * g n
    simp_rw [ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  calc
    _ = ∑ n ∈ Ioc 0 N, (f * ArithmeticFunction.zeta) n := by
      rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, mask]
    _ = ∑ j ∈ Ioc 0 N, ∑ n ∈ Ioc y (N / j), Λ n := by
      rw [mul_comm, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro j hj
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hj).1.ne', Nat.cast_one, one_mul]
      simpa only [mul_one] using mask (N / j) (fun _ => 1)
    _ = _ := by
      symm
      refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N (y + 1))) ?_
      intro j hj hj_out
      have hj0 := (mem_Ioc.mp hj).1
      have hjbig : N / (y + 1) < j := by
        simpa [mem_Ioc, hj0] using hj_out
      have hjtail : N / j ≤ y := by
        by_contra! h
        have hprod := (Nat.le_div_iff_mul_le hj0).mp (show y + 1 ≤ N / j by omega)
        exact (not_le_of_gt hjbig) ((Nat.le_div_iff_mul_le (by omega)).mpr
          (by simpa [Nat.mul_comm] using hprod))
      rw [Ioc_eq_empty_of_le hjtail, sum_empty]

/-- The discrete high-tail correction in ST3, with the exact cofactor endpoint.
Since the first admissible integer is `y + 1`, no index greater than
`⌊x / (y + 1)⌋₊` can contribute. -/
theorem high_tail_sawtooth (y : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Ioc y ⌊x⌋₊, Λ n * Int.fract (x / (n : ℝ))) =
      x * (∑ n ∈ Ioc y ⌊x⌋₊, Λ n / (n : ℝ)) -
      (∑ j ∈ Ioc 0 ⌊x / (y + 1 : ℕ)⌋₊, ∑ n ∈ Ioc y ⌊x / (j : ℝ)⌋₊, Λ n) := by
  rw [sum_fract_eq _ hx]
  simp_rw [Nat.floor_div_natCast]
  rw [sum_tail_floor]

end Zeta23.Step4Compression.Native.DirectSampling

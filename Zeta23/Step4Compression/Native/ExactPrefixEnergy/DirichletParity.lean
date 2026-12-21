import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ParitySums
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Complex finite Dirichlet parity recurrences

The actual Möbius prefix and its odd/even restrictions have exact halving
recurrences at every complex parameter. The natural cutoff zero is included.
Iteration terminates by N < 2^N; no analytic estimate or convergence premise
is used to obtain the complete finite-support expansion.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

def moebiusDirichlet (N : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Ioc 0 N, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)

def oddMoebiusDirichlet (N : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Ioc 0 N with Odd d, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)

def evenMoebiusDirichlet (N : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Ioc 0 N with Even d, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)

@[simp] theorem moebiusDirichlet_zero (s : ℂ) : moebiusDirichlet 0 s = 0 := by
  simp [moebiusDirichlet]

@[simp] theorem oddMoebiusDirichlet_zero (s : ℂ) : oddMoebiusDirichlet 0 s = 0 := by
  simp [oddMoebiusDirichlet]

@[simp] theorem evenMoebiusDirichlet_zero (s : ℂ) : evenMoebiusDirichlet 0 s = 0 := by
  simp [evenMoebiusDirichlet]

theorem moebiusDirichlet_eq_odd_add_even (N : ℕ) (s : ℂ) :
    moebiusDirichlet N s = oddMoebiusDirichlet N s + evenMoebiusDirichlet N s := by
  unfold moebiusDirichlet oddMoebiusDirichlet evenMoebiusDirichlet
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases ho : Odd d
  · have he : ¬ Even d := Nat.not_even_iff_odd.mpr ho
    simp [ho, he]
  · have he : Even d := Nat.not_odd_iff_even.mp ho
    simp [ho, he]

theorem complex_even_prefix_halved (f : ℕ → ℂ) (N : ℕ) :
    (∑ d ∈ Ioc 0 N with Even d, f d) = ∑ d ∈ Ioc 0 (N / 2), f (2 * d) := by
  symm
  refine sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := mem_Ioc.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, even_two_mul d⟩
  · intro d hd e he h
    omega
  · intro e he
    rcases mem_filter.mp he with ⟨heI, heEven⟩
    have he' := mem_Ioc.mp heI
    rcases heEven with ⟨d, hd⟩
    exact ⟨d, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro d hd
    rfl

theorem evenMoebiusDirichlet_eq_halved (N : ℕ) (s : ℂ) :
    evenMoebiusDirichlet N s = -((2 : ℂ) ^ (-s)) * oddMoebiusDirichlet (N / 2) s := by
  rw [evenMoebiusDirichlet, complex_even_prefix_halved,
    oddMoebiusDirichlet, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d _
  rw [moebius_double]
  by_cases ho : Odd d
  · simp only [ho, if_pos, Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
    have hp := Complex.natCast_mul_natCast_cpow 2 d (-s)
    simp only [Nat.cast_ofNat] at hp
    rw [hp]
    ring
  · simp [ho]

theorem moebiusDirichlet_eq_odd_sub_halved (N : ℕ) (s : ℂ) :
    moebiusDirichlet N s = oddMoebiusDirichlet N s -
      (2 : ℂ) ^ (-s) * oddMoebiusDirichlet (N / 2) s := by
  rw [moebiusDirichlet_eq_odd_add_even, evenMoebiusDirichlet_eq_halved]
  ring

theorem oddMoebiusDirichlet_recurrence (N : ℕ) (s : ℂ) :
    oddMoebiusDirichlet N s = moebiusDirichlet N s +
      (2 : ℂ) ^ (-s) * oddMoebiusDirichlet (N / 2) s := by
  rw [moebiusDirichlet_eq_odd_sub_halved]
  ring

theorem oddMoebiusDirichlet_iterate (N K : ℕ) (s : ℂ) :
    oddMoebiusDirichlet N s =
      (∑ j ∈ range K, ((2 : ℂ) ^ (-s)) ^ j * moebiusDirichlet (N / 2 ^ j) s) +
        ((2 : ℂ) ^ (-s)) ^ K * oddMoebiusDirichlet (N / 2 ^ K) s := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, sum_range_succ, oddMoebiusDirichlet_recurrence (N / 2 ^ K) s,
      Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [pow_succ]
    ring

theorem oddMoebiusDirichlet_eq_finite_halving_sum (N : ℕ) (s : ℂ) :
    oddMoebiusDirichlet N s = ∑ j ∈ range N,
      (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s := by
  have h := oddMoebiusDirichlet_iterate N N s
  rw [Nat.div_eq_of_lt N.lt_two_pow_self, oddMoebiusDirichlet_zero, mul_zero, add_zero] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  rw [show -(j : ℂ) * s = (j : ℂ) * (-s) by ring, Complex.cpow_nat_mul]

theorem dirichlet_halving_term_eq_zero (N j : ℕ) (s : ℂ) (hj : N ≤ j) :
    (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s = 0 := by
  have hp : N < 2 ^ j := N.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.div_eq_of_lt hp, moebiusDirichlet_zero, mul_zero]

theorem dirichlet_halving_summable (N : ℕ) (s : ℂ) :
    Summable (fun j : ℕ =>
      (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s) := by
  exact summable_of_ne_finset_zero (s := range N) (fun j hj =>
    dirichlet_halving_term_eq_zero N j s (Nat.le_of_not_gt (by simpa using hj)))

theorem oddMoebiusDirichlet_eq_complete_halving_sum (N : ℕ) (s : ℂ) :
    oddMoebiusDirichlet N s = ∑' j : ℕ,
      (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s := by
  rw [tsum_eq_sum (s := range N) (fun j hj =>
    dirichlet_halving_term_eq_zero N j s (Nat.le_of_not_gt (by simpa using hj)))]
  exact oddMoebiusDirichlet_eq_finite_halving_sum N s

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

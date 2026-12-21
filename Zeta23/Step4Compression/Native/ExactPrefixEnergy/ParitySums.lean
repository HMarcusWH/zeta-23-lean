import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Source
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Actual finite Möbius parity identities

The raw source totals are derived from the genuine Möbius doubling rule, not
from numerically checked prefixes. All finite sums use positive indices and the
identities include the empty cutoff. Complex Dirichlet recurrences and analytic
estimates are deliberately not asserted here.
-/

noncomputable section

open Finset
open scoped BigOperators ArithmeticFunction.zeta

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem moebius_double_of_odd (n : ℕ) (hn : Odd n) :
    ArithmeticFunction.moebius (2 * n) = -ArithmeticFunction.moebius n := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (Nat.prime_two.coprime_iff_not_dvd.mpr hn.not_two_dvd_nat),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

theorem moebius_double_of_even (n : ℕ) (hn : Even n) :
    ArithmeticFunction.moebius (2 * n) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsq
  have hdiv : 2 * 2 ∣ 2 * n := by
    rcases hn with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hunit := hsq 2 hdiv
  norm_num at hunit

theorem moebius_double (n : ℕ) :
    ArithmeticFunction.moebius (2 * n) =
      if Odd n then -ArithmeticFunction.moebius n else 0 := by
  by_cases hn : Odd n
  · simp [hn, moebius_double_of_odd n hn]
  · simp [hn, moebius_double_of_even n (Nat.not_odd_iff_even.mp hn)]

def prefixSum (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, f d

def oddPrefix (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N with Odd d, f d

def evenPrefix (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N with Even d, f d

def mertens (N : ℕ) : ℝ := prefixSum (fun d => (ArithmeticFunction.moebius d : ℝ)) N

def reciprocalMertens (N : ℕ) : ℝ :=
  prefixSum (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) N

def oddReciprocalMertens (N : ℕ) : ℝ :=
  oddPrefix (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) N

@[simp] theorem prefixSum_zero (f : ℕ → ℝ) : prefixSum f 0 = 0 := by simp [prefixSum]
@[simp] theorem oddPrefix_zero (f : ℕ → ℝ) : oddPrefix f 0 = 0 := by simp [oddPrefix]
@[simp] theorem evenPrefix_zero (f : ℕ → ℝ) : evenPrefix f 0 = 0 := by simp [evenPrefix]

theorem prefixSum_eq_odd_add_even (f : ℕ → ℝ) (N : ℕ) :
    prefixSum f N = oddPrefix f N + evenPrefix f N := by
  unfold prefixSum oddPrefix evenPrefix
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases ho : Odd d
  · have he : ¬ Even d := Nat.not_even_iff_odd.mpr ho
    simp [ho, he]
  · have he : Even d := Nat.not_odd_iff_even.mp ho
    simp [ho, he]

theorem evenPrefix_double (f : ℕ → ℝ) (J : ℕ) :
    evenPrefix f (2 * J) = ∑ d ∈ Ioc 0 J, f (2 * d) := by
  unfold evenPrefix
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

theorem evenPrefix_halved (f : ℕ → ℝ) (N : ℕ) :
    evenPrefix f N = ∑ d ∈ Ioc 0 (N / 2), f (2 * d) := by
  unfold evenPrefix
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

theorem even_moebius_double_sum (J : ℕ) :
    evenPrefix (fun d => (ArithmeticFunction.moebius d : ℝ)) (2 * J) =
      -oddPrefix (fun d => (ArithmeticFunction.moebius d : ℝ)) J := by
  rw [evenPrefix_double, oddPrefix, sum_filter, ← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  rw [moebius_double]
  by_cases ho : Odd d <;> simp [ho]

theorem even_reciprocal_double_sum (J : ℕ) :
    evenPrefix (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) (2 * J) =
      -oddReciprocalMertens J / 2 := by
  rw [evenPrefix_double, oddReciprocalMertens, oddPrefix, sum_filter,
    ← sum_neg_distrib, sum_div_const]
  apply sum_congr rfl
  intro d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
  rw [moebius_double]
  by_cases ho : Odd d
  · simp only [ho, if_pos, Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hd0]
  · simp [ho]

theorem even_reciprocal_half_sum (N : ℕ) :
    evenPrefix (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) N =
      -oddReciprocalMertens (N / 2) / 2 := by
  rw [evenPrefix_halved, oddReciprocalMertens, oddPrefix, sum_filter,
    ← sum_neg_distrib, sum_div_const]
  apply sum_congr rfl
  intro d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
  rw [moebius_double]
  by_cases ho : Odd d
  · simp only [ho, if_pos, Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hd0]
  · simp [ho]

theorem reciprocalMertens_eq_odd_sub_half (N : ℕ) :
    reciprocalMertens N = oddReciprocalMertens N - oddReciprocalMertens (N / 2) / 2 := by
  rw [reciprocalMertens, prefixSum_eq_odd_add_even, even_reciprocal_half_sum]
  unfold oddReciprocalMertens
  ring

@[simp] theorem prefixSum_one (N : ℕ) : prefixSum (fun _ => 1) N = (N : ℝ) := by
  simp [prefixSum]

@[simp] theorem evenPrefix_one (N : ℕ) : evenPrefix (fun _ => 1) N = (N / 2 : ℕ) := by
  rw [evenPrefix_halved]
  simp

theorem oddPrefix_one (N : ℕ) : oddPrefix (fun _ => 1) N = (N : ℝ) - (N / 2 : ℕ) := by
  have h := prefixSum_eq_odd_add_even (fun _ => (1 : ℝ)) N
  rw [prefixSum_one, evenPrefix_one] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

private theorem filtered_tail_eq_sub (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (J : ℕ) :
    (∑ d ∈ Ioc J (2 * J) with p d, f d) =
      (∑ d ∈ Ioc 0 (2 * J) with p d, f d) - (∑ d ∈ Ioc 0 J with p d, f d) := by
  simp only [sum_filter]
  apply (eq_sub_iff_add_eq).mpr
  simpa only [add_comm] using
    sum_Ioc_consecutive (fun d => if p d then f d else 0) (Nat.zero_le J)
      (show J ≤ 2 * J by omega)

theorem even_tail_card (J : ℕ) (heven : Even J) :
    (((Ioc J (2 * J)).filter Even).card : ℝ) = (J / 2 : ℕ) := by
  have h := filtered_tail_eq_sub (fun _ => (1 : ℝ)) Even J
  change (∑ _d ∈ Ioc J (2 * J) with Even _d, (1 : ℝ)) =
      evenPrefix (fun _ => 1) (2 * J) - evenPrefix (fun _ => 1) J at h
  rw [evenPrefix_one, evenPrefix_one] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, show 2 * J / 2 = J by omega] at h
  have hhalf : J / 2 + J / 2 = J := by
    rcases heven with ⟨k, hk⟩
    omega
  have hhalfR : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by omega)
  linarith

theorem odd_tail_card (J : ℕ) (heven : Even J) :
    (((Ioc J (2 * J)).filter Odd).card : ℝ) = (J / 2 : ℕ) := by
  have h := filtered_tail_eq_sub (fun _ => (1 : ℝ)) Odd J
  change (∑ _d ∈ Ioc J (2 * J) with Odd _d, (1 : ℝ)) =
      oddPrefix (fun _ => 1) (2 * J) - oddPrefix (fun _ => 1) J at h
  rw [oddPrefix_one, oddPrefix_one] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, show 2 * J / 2 = J by omega, Nat.cast_mul,
    Nat.cast_ofNat] at h
  have hhalf : J / 2 + J / 2 = J := by
    rcases heven with ⟨k, hk⟩
    omega
  have hhalfR : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by omega)
  linarith

theorem mertens_double_eq_odd_tail (J : ℕ) :
    mertens (2 * J) =
      ∑ d ∈ Ioc J (2 * J) with Odd d, (ArithmeticFunction.moebius d : ℝ) := by
  rw [filtered_tail_eq_sub, mertens, prefixSum_eq_odd_add_even,
    even_moebius_double_sum]
  unfold oddPrefix
  ring

private theorem sum_parity_coeff (s : Finset ℕ) (f : ℕ → ℝ) (o e : ℝ) :
    (∑ d ∈ s, (if Odd d then o else e) * f d) =
      o * (∑ d ∈ s with Odd d, f d) + e * (∑ d ∈ s with Even d, f d) := by
  rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases ho : Odd d
  · have he : ¬ Even d := Nat.not_even_iff_odd.mpr ho
    simp [ho, he]
  · have he : Even d := Nat.not_odd_iff_even.mp ho
    simp [ho, he]

private theorem sum_scaled_prefix (f : ℕ → ℝ) (J : ℕ) (o e : ℝ) :
    (∑ d ∈ Ioc 0 (2 * J), if d ≤ J then f d else (if Odd d then o else e) * f d) =
      prefixSum f J + o * (oddPrefix f (2 * J) - oddPrefix f J) +
      e * (evenPrefix f (2 * J) - evenPrefix f J) := by
  rw [← sum_Ioc_consecutive _ (Nat.zero_le J) (show J ≤ 2 * J by omega)]
  have hprefix : (∑ d ∈ Ioc 0 J,
      if d ≤ J then f d else (if Odd d then o else e) * f d) = prefixSum f J := by
    apply sum_congr rfl
    intro d hd
    exact if_pos (mem_Ioc.mp hd).2
  have htail : (∑ d ∈ Ioc J (2 * J),
      if d ≤ J then f d else (if Odd d then o else e) * f d) =
      ∑ d ∈ Ioc J (2 * J), (if Odd d then o else e) * f d := by
    apply sum_congr rfl
    intro d hd
    exact if_neg (not_le.mpr (mem_Ioc.mp hd).1)
  rw [hprefix, htail, sum_parity_coeff,
    filtered_tail_eq_sub f Odd J, filtered_tail_eq_sub f Even J]
  unfold oddPrefix evenPrefix
  ring

/-- The exact unweighted raw total, valid even at the empty cutoff. -/
theorem rawTotal_eq_parity_formula (J : ℕ) (o e : ℝ) :
    rawTotal J o e = (1 - e) * mertens J + o * mertens (2 * J) := by
  have hsource : rawTotal J o e =
      ∑ d ∈ Ioc 0 (2 * J), if d ≤ J then (ArithmeticFunction.moebius d : ℝ)
        else (if Odd d then o else e) * (ArithmeticFunction.moebius d : ℝ) := by
    apply sum_congr rfl
    intro d hd
    have hd' := mem_Ioc.mp hd
    simp [rawWeight, hd'.1.ne', hd'.2]
  rw [hsource, sum_scaled_prefix]
  unfold mertens
  rw [prefixSum_eq_odd_add_even _ J, prefixSum_eq_odd_add_even _ (2 * J),
    even_moebius_double_sum]
  ring

/-- The exact reciprocal raw total, with its odd-prefix correction retained. -/
theorem rawMoment_eq_parity_formula (J : ℕ) (o e : ℝ) :
    rawMoment J o e = (1 - e) * reciprocalMertens J +
      o * reciprocalMertens (2 * J) + (e - o) * oddReciprocalMertens J / 2 := by
  have hsource : rawMoment J o e =
      ∑ d ∈ Ioc 0 (2 * J), if d ≤ J then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)
        else (if Odd d then o else e) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) := by
    apply sum_congr rfl
    intro d hd
    have hd' := mem_Ioc.mp hd
    by_cases hpre : d ≤ J
    · simp [rawWeight, hd'.1.ne', hpre]
    · by_cases ho : Odd d <;>
        simp [rawWeight, hd'.1.ne', hpre, hd'.2, ho, mul_div_assoc]
  rw [hsource, sum_scaled_prefix]
  unfold reciprocalMertens
  rw [prefixSum_eq_odd_add_even _ J, prefixSum_eq_odd_add_even _ (2 * J),
    even_reciprocal_double_sum]
  unfold oddReciprocalMertens
  ring

/-- Exact divisor inversion at every positive integer endpoint. -/
theorem moebius_floor_sum (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ Ioc 0 n, (ArithmeticFunction.moebius d : ℝ) * (n / d : ℕ)) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  have hmem : 1 ∈ Ioc 0 n := mem_Ioc.mpr ⟨by omega, hn⟩
  calc
    _ = ∑ d ∈ Ioc 0 n, (1 : ArithmeticFunction ℝ) d := by
      simpa only [ArithmeticFunction.intCoe_apply] using h.symm
    _ = 1 := by simp [ArithmeticFunction.one_apply, hmem]

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

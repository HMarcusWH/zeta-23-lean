import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Repair
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ParitySums
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Elementary coefficient bounds for the actual source

The reciprocal Möbius bound follows directly from finite divisor inversion.
No Mertens cancellation estimate, zero-free region, or RH premise is used.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem abs_moebius_real_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem abs_moebius_sum_le_card (s : Finset ℕ) :
    |∑ d ∈ s, (ArithmeticFunction.moebius d : ℝ)| ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ d ∈ s, |(ArithmeticFunction.moebius d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ s, (1 : ℝ) := sum_le_sum fun d _ => abs_moebius_real_le_one d
    _ = _ := by simp

theorem reciprocalMertens_floor_identity (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * reciprocalMertens n = 1 + ∑ d ∈ Ioc 0 n,
      (ArithmeticFunction.moebius d : ℝ) * Int.fract ((n : ℝ) / (d : ℝ)) := by
  have hcast (d : ℕ) : (⌊(n : ℝ) / (d : ℝ)⌋ : ℝ) = ((n / d : ℕ) : ℝ) := by
    rw [← natCast_floor_eq_intCast_floor
      (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)), Nat.floor_div_natCast]
    simp
  have hfloor : (∑ d ∈ Ioc 0 n,
      (ArithmeticFunction.moebius d : ℝ) * (⌊(n : ℝ) / (d : ℝ)⌋ : ℝ)) = 1 := by
    simp_rw [hcast]
    exact moebius_floor_sum n hn
  have hscaled : (∑ d ∈ Ioc 0 n,
      (ArithmeticFunction.moebius d : ℝ) * ((n : ℝ) / (d : ℝ))) =
      (n : ℝ) * reciprocalMertens n := by
    unfold reciprocalMertens prefixSum
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  simp only [Int.fract, mul_sub, sum_sub_distrib]
  rw [hscaled, hfloor]
  ring

/-- The elementary reciprocal Möbius estimate, including the empty sum. -/
theorem reciprocalMertens_abs_le_one (n : ℕ) : |reciprocalMertens n| ≤ 1 := by
  by_cases hn0 : n = 0
  · subst n
    simp [reciprocalMertens]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let F : ℕ → ℝ := fun d =>
    (ArithmeticFunction.moebius d : ℝ) * Int.fract ((n : ℝ) / (d : ℝ))
  have hmem : 1 ∈ Ioc 0 n := mem_Ioc.mpr ⟨by omega, hn⟩
  have hFone : F 1 = 0 := by simp [F]
  have hsum : (∑ d ∈ Ioc 0 n, F d) = ∑ d ∈ (Ioc 0 n).erase 1, F d := by
    have h := sum_erase_add (Ioc 0 n) F hmem
    simpa only [hFone, add_zero] using h.symm
  have hcard : ((Ioc 0 n).erase 1).card = n - 1 := by
    rw [card_erase_of_mem hmem]
    simp
  have hbound : |∑ d ∈ (Ioc 0 n).erase 1, F d| ≤ (n : ℝ) - 1 := by
    calc
      _ ≤ ∑ d ∈ (Ioc 0 n).erase 1, |F d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Ioc 0 n).erase 1, (1 : ℝ) := by
        apply sum_le_sum
        intro d hd
        unfold F
        rw [abs_mul, abs_of_nonneg (Int.fract_nonneg ((n : ℝ) / (d : ℝ)))]
        simpa only [one_mul] using mul_le_mul (abs_moebius_real_le_one d)
          (Int.fract_lt_one ((n : ℝ) / (d : ℝ))).le
          (Int.fract_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = (n : ℝ) - 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one, hcard]
        simp [Nat.cast_sub (show 1 ≤ n by omega)]
  have hscaled : |(n : ℝ) * reciprocalMertens n| ≤ (n : ℝ) := by
    rw [reciprocalMertens_floor_identity n hn]
    change |1 + ∑ d ∈ Ioc 0 n, F d| ≤ (n : ℝ)
    rw [hsum]
    have htriangle := abs_add_le (1 : ℝ) (∑ d ∈ (Ioc 0 n).erase 1, F d)
    norm_num only [abs_one] at htriangle
    linarith
  rw [abs_mul, abs_of_pos hnR] at hscaled
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hscaled) hnR

/-- The odd reciprocal prefix is bounded by the finite halving recurrence. -/
theorem oddReciprocalMertens_abs_le_two (N : ℕ) : |oddReciprocalMertens N| ≤ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · subst N
      simp [oddReciprocalMertens]
    have hsmall : N / 2 < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN) (by omega)
    have hrec := ih (N / 2) hsmall
    have heq : oddReciprocalMertens N =
        reciprocalMertens N + oddReciprocalMertens (N / 2) / 2 := by
      have h := reciprocalMertens_eq_odd_sub_half N
      linarith
    rw [heq]
    have hdiv : |oddReciprocalMertens (N / 2) / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have htriangle := abs_add_le (reciprocalMertens N) (oddReciprocalMertens (N / 2) / 2)
    have hfirst := reciprocalMertens_abs_le_one N
    linarith

theorem mertens_two : mertens 2 = 0 := by
  have hs : Ioc 0 (2 : ℕ) = {1, 2} := by decide
  rw [mertens, prefixSum, hs]
  norm_num [ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]

theorem abs_mertens_add_two_le (J : ℕ) (hJ : 2 ≤ J) :
    |mertens J + 2| ≤ (J : ℝ) := by
  have hsum : mertens J = ∑ d ∈ Ioc 2 J, (ArithmeticFunction.moebius d : ℝ) := by
    have h := sum_Ioc_consecutive (fun d => (ArithmeticFunction.moebius d : ℝ))
      (show 0 ≤ 2 by omega) hJ
    change mertens 2 + (∑ d ∈ Ioc 2 J, (ArithmeticFunction.moebius d : ℝ)) = mertens J at h
    rw [mertens_two, zero_add] at h
    exact h.symm
  have hbound := abs_moebius_sum_le_card (Ioc 2 J)
  have hcard : ((Ioc 2 J).card : ℝ) = (J : ℝ) - 2 := by
    simp [Nat.cast_sub hJ]
  rw [hcard] at hbound
  rw [hsum]
  have ht := abs_add_le (∑ d ∈ Ioc 2 J, (ArithmeticFunction.moebius d : ℝ)) (2 : ℝ)
  norm_num at ht
  linarith

theorem abs_mertens_double_le_cutoff (J : ℕ) : |mertens (2 * J)| ≤ (J : ℝ) := by
  rw [mertens_double_eq_odd_tail]
  calc
    _ ≤ (((Ioc J (2 * J)).filter Odd).card : ℝ) := abs_moebius_sum_le_card _
    _ ≤ ((Ioc J (2 * J)).card : ℝ) := by exact_mod_cast card_filter_le (Ioc J (2 * J)) Odd
    _ = (J : ℝ) := by simp [show 2 * J - J = J by omega]

theorem abs_mertens_le_half (J : ℕ) (heven : Even J) :
    |mertens J| ≤ (J / 2 : ℕ) := by
  have hJ : J = 2 * (J / 2) := by
    have h := half_add_half J heven
    omega
  conv_lhs => rw [hJ]
  exact abs_mertens_double_le_cutoff (J / 2)

theorem abs_mertens_double_le_half (J : ℕ) (heven : Even J) :
    |mertens (2 * J)| ≤ (J / 2 : ℕ) := by
  rw [mertens_double_eq_odd_tail]
  exact (abs_moebius_sum_le_card _).trans_eq (odd_tail_card J heven)

theorem rawMoment_abs_le (J : ℕ) (o e : ℝ) :
    |rawMoment J o e| ≤ |1 - e| + |o| + |o - e| := by
  rw [rawMoment_eq_parity_formula]
  have hfirst : |(1 - e) * reciprocalMertens J| ≤ |1 - e| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (reciprocalMertens_abs_le_one J) (abs_nonneg (1 - e))
  have hsecond : |o * reciprocalMertens (2 * J)| ≤ |o| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (reciprocalMertens_abs_le_one (2 * J)) (abs_nonneg o)
  have hthird : |(e - o) * oddReciprocalMertens J / 2| ≤ |o - e| := by
    have hhalf : |oddReciprocalMertens J| / 2 ≤ 1 := by
      have h := oddReciprocalMertens_abs_le_two J
      linarith
    calc
      _ = |e - o| * (|oddReciprocalMertens J| / 2) := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ |e - o| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hhalf (abs_nonneg (e - o))
      _ = |o - e| := abs_sub_comm e o
  have h12 := abs_add_le ((1 - e) * reciprocalMertens J) (o * reciprocalMertens (2 * J))
  have h123 := abs_add_le ((1 - e) * reciprocalMertens J + o * reciprocalMertens (2 * J))
    ((e - o) * oddReciprocalMertens J / 2)
  linarith

theorem rawTotal_add_two_abs_le (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    |rawTotal J o e + 2| ≤ (J : ℝ) + |o| * (J / 2 : ℕ) + |e| * (J / 2 : ℕ) := by
  have hJ2 : 2 ≤ J := by
    rcases heven with ⟨k, hk⟩
    omega
  have hrewrite : rawTotal J o e + 2 =
      (mertens J + 2) + o * mertens (2 * J) + (-e) * mertens J := by
    rw [rawTotal_eq_parity_formula]
    ring
  rw [hrewrite]
  calc
    _ ≤ |(mertens J + 2) + o * mertens (2 * J)| + |(-e) * mertens J| := abs_add_le _ _
    _ ≤ (|mertens J + 2| + |o * mertens (2 * J)|) + |(-e) * mertens J| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = |mertens J + 2| + |o| * |mertens (2 * J)| + |e| * |mertens J| := by
      rw [abs_mul, abs_mul, abs_neg]
    _ ≤ (J : ℝ) + |o| * (J / 2 : ℕ) + |e| * (J / 2 : ℕ) :=
      add_le_add (add_le_add (abs_mertens_add_two_le J hJ2)
        (mul_le_mul_of_nonneg_left (abs_mertens_double_le_half J heven) (abs_nonneg o)))
        (mul_le_mul_of_nonneg_left (abs_mertens_le_half J heven) (abs_nonneg e))

theorem repairTotal_abs_le (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    |repairTotal J o e| ≤ 2 + |o| + |e| := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hhalf : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by
      have h := half_add_half J heven
      omega)
  rw [repairTotal, abs_div, abs_mul, abs_of_pos hj]
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ hj).mpr
  calc
    2 * |rawTotal J o e + 2| ≤
        2 * ((J : ℝ) + |o| * (J / 2 : ℕ) + |e| * (J / 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (rawTotal_add_two_abs_le J o e hJ heven) (by norm_num)
    _ = (2 + |o| + |e|) * (J : ℝ) := by
      rw [← hhalf]
      ring

theorem repairFirst_abs_le_moments (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    |repairFirst J o e| ≤ 12 * |rawMoment J o e| + 3 * |repairTotal J o e| := by
  have hD := repairGap_pos J hJ heven
  have hL := mul_le_mul_of_nonneg_right (one_twelfth_le_repairGap J hJ heven)
    (abs_nonneg (rawMoment J o e))
  have hS := mul_le_mul_of_nonneg_right (harmonicSecond_le_three_mul_gap J heven)
    (abs_nonneg (repairTotal J o e))
  rw [repairFirst, abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have hnum : |-rawMoment J o e - harmonicSecond ℝ J * repairTotal J o e| ≤
      |rawMoment J o e| + harmonicSecond ℝ J * |repairTotal J o e| := by
    simpa only [sub_eq_add_neg, abs_neg, abs_mul,
      abs_of_nonneg (harmonicSecond_nonneg J)] using
      abs_add_le (-rawMoment J o e) (-(harmonicSecond ℝ J * repairTotal J o e))
  nlinarith

theorem repairSecond_abs_le_moments (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    |repairSecond J o e| ≤ 12 * |rawMoment J o e| + 4 * |repairTotal J o e| := by
  have hD := repairGap_pos J hJ heven
  have hL := mul_le_mul_of_nonneg_right (one_twelfth_le_repairGap J hJ heven)
    (abs_nonneg (rawMoment J o e))
  have hS := mul_le_mul_of_nonneg_right (harmonicFirst_le_four_mul_gap J heven)
    (abs_nonneg (repairTotal J o e))
  rw [repairSecond, abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have hnum : |harmonicFirst ℝ J * repairTotal J o e + rawMoment J o e| ≤
      harmonicFirst ℝ J * |repairTotal J o e| + |rawMoment J o e| := by
    simpa only [abs_mul, abs_of_nonneg (harmonicFirst_nonneg J)] using
      abs_add_le (harmonicFirst ℝ J * repairTotal J o e) (rawMoment J o e)
  nlinarith

theorem repairFirst_abs_le_parameters (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    |repairFirst J o e| ≤
      12 * (|1 - e| + |o| + |o - e|) + 4 * (2 + |o| + |e|) := by
  have h := repairFirst_abs_le_moments J o e hJ heven
  have hL := rawMoment_abs_le J o e
  have hS := repairTotal_abs_le J o e hJ heven
  have hnonneg : 0 ≤ 2 + |o| + |e| := by positivity
  linarith

theorem repairSecond_abs_le_parameters (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    |repairSecond J o e| ≤
      12 * (|1 - e| + |o| + |o - e|) + 4 * (2 + |o| + |e|) := by
  have h := repairSecond_abs_le_moments J o e hJ heven
  have hL := rawMoment_abs_le J o e
  have hS := repairTotal_abs_le J o e hJ heven
  linarith

/-- The source-specific coefficient cap in the written analytic proof. -/
def coefficientCap (o e : ℝ) : ℝ :=
  max 1 (max |o| |e| + 12 * (|1 - e| + |o| + |o - e|) + 4 * (2 + |o| + |e|))

theorem rawWeight_tail_abs_le (J d : ℕ) (o e : ℝ) (hJd : J < d) (hdJ : d ≤ 2 * J) :
    |rawWeight J o e d| ≤ max |o| |e| := by
  by_cases ho : Odd d
  · rw [rawWeight_odd_tail J d o e hJd hdJ ho, abs_mul]
    have hmul : |o| * |(ArithmeticFunction.moebius d : ℝ)| ≤ |o| := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_moebius_real_le_one d) (abs_nonneg o)
    exact hmul.trans (le_max_left _ _)
  · rw [rawWeight_even_tail J d o e hJd hdJ (Nat.not_odd_iff_even.mp ho), abs_mul]
    have hmul : |e| * |(ArithmeticFunction.moebius d : ℝ)| ≤ |e| := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_moebius_real_le_one d) (abs_nonneg e)
    exact hmul.trans (le_max_right _ _)

/-- Uniform cap for every coefficient of each actual fixed parity source. -/
theorem repairedWeight_abs_le_cap (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) (d : ℕ) :
    |repairedWeight J o e d| ≤ coefficientCap o e := by
  let B := 12 * (|1 - e| + |o| + |o - e|) + 4 * (2 + |o| + |e|)
  have hone : 1 ≤ coefficientCap o e := le_max_left _ _
  have hcap : max |o| |e| + B ≤ coefficientCap o e := by
    simpa only [B, coefficientCap, add_assoc] using
      le_max_right (1 : ℝ)
        (max |o| |e| + 12 * (|1 - e| + |o| + |o - e|) + 4 * (2 + |o| + |e|))
  by_cases hd0 : d = 0
  · subst d
    simpa only [repairedWeight_zero, abs_zero] using (zero_le_one.trans hone)
  by_cases hpre : d ≤ J
  · rw [repairedWeight_prefix J d o e (Nat.pos_of_ne_zero hd0) hpre]
    exact (abs_moebius_real_le_one d).trans hone
  by_cases hout : 2 * J < d
  · rw [repairedWeight_outside J d o e hout, abs_zero]
    exact zero_le_one.trans hone
  have hraw := rawWeight_tail_abs_le J d o e (lt_of_not_ge hpre) (le_of_not_gt hout)
  by_cases hf : d ∈ firstBlock J
  · rw [repairedWeight_first J d o e hf]
    exact (abs_add_le _ _).trans
      ((add_le_add hraw (repairFirst_abs_le_parameters J o e hJ heven)).trans hcap)
  · have hs : d ∈ secondBlock J := by
      simp only [firstBlock, mem_Ioc, not_and] at hf
      simp only [secondBlock, mem_Ioc]
      omega
    rw [repairedWeight_second J d o e hs]
    exact (abs_add_le _ _).trans
      ((add_le_add hraw (repairSecond_abs_le_parameters J o e hJ heven)).trans hcap)

theorem basis00_coefficient_cap (J : ℕ) (hJ : 0 < J) (heven : Even J) (d : ℕ) :
    |repairedWeight J (0 : ℝ) 0 d| ≤ 49 := by
  exact (repairedWeight_abs_le_cap J 0 0 hJ heven d).trans (by norm_num [coefficientCap])

theorem basis10_coefficient_cap (J : ℕ) (hJ : 0 < J) (heven : Even J) (d : ℕ) :
    |repairedWeight J (1 : ℝ) 0 d| ≤ 49 := by
  exact (repairedWeight_abs_le_cap J 1 0 hJ heven d).trans (by norm_num [coefficientCap])

theorem basis01_coefficient_cap (J : ℕ) (hJ : 0 < J) (heven : Even J) (d : ℕ) :
    |repairedWeight J (0 : ℝ) 1 d| ≤ 49 := by
  exact (repairedWeight_abs_le_cap J 0 1 hJ heven d).trans (by norm_num [coefficientCap])

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

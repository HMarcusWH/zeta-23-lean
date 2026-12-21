import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Repair
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ParitySums
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exact prefix, boundedness, periodicity and zero mean

The residual uses the actual floor expression and the repaired source.  A
factorial is used as an explicit positive common period; no new residual or
finite approximation is substituted for the source.
-/

noncomputable section

open Finset
open scoped BigOperators ArithmeticFunction.zeta

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

/-- The complete actual floor residual at an arbitrary real argument. -/
def residual (J : ℕ) (o e x : ℝ) : ℝ :=
  1 - ∑ d ∈ sourceSupport J, repairedWeight J o e d * (⌊x / (d : ℝ)⌋ : ℝ)

/-- A positive common integer period of every denominator in the source. -/
def commonPeriod (J : ℕ) : ℕ := (2 * J).factorial

theorem commonPeriod_pos (J : ℕ) : 0 < commonPeriod J := Nat.factorial_pos _

theorem source_dvd_commonPeriod (J d : ℕ) (hd : d ∈ sourceSupport J) :
    d ∣ commonPeriod J := by
  have hd' : 0 < d ∧ d ≤ 2 * J := mem_Ioc.mp hd
  exact Nat.dvd_factorial hd'.1 hd'.2

/-- The actual real residual is constant on every half-open integer unit cell. -/
theorem residual_unit_cell (J : ℕ) (o e : ℝ) (k : ℕ) (x : ℝ)
    (hk : (k : ℝ) ≤ x) (hx : x < (k : ℝ) + 1) :
    residual J o e x = residual J o e (k : ℝ) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hk
  have hfloor : Nat.floor x = k := (Nat.floor_eq_iff hx0).mpr ⟨hk, hx⟩
  unfold residual
  congr 1
  apply sum_congr rfl
  intro d hd
  have hcast (y : ℝ) (hy : 0 ≤ y) :
      (⌊y / (d : ℝ)⌋ : ℝ) = ((Nat.floor y / d : ℕ) : ℝ) := by
    rw [← natCast_floor_eq_intCast_floor (div_nonneg hy (Nat.cast_nonneg d)),
      Nat.floor_div_natCast]
  rw [hcast x hx0, hcast (k : ℝ) (Nat.cast_nonneg k)]
  simp [hfloor]

/-- The source is identically zero throughout the full half-open prefix interval. -/
theorem residual_prefix (J : ℕ) (o e x : ℝ)
    (hx : 1 ≤ x) (hxJ : x < (J : ℝ) + 1) : residual J o e x = 0 := by
  have hx0 : 0 ≤ x := by linarith
  let n := Nat.floor x
  have hn : 0 < n := by
    have h := Nat.le_floor (n := 1) (by simpa using hx)
    exact h
  have hnJ : n ≤ J := by
    have h : Nat.floor x < J + 1 := (Nat.floor_lt hx0).mpr (by simpa using hxJ)
    omega
  have hfloor (d : ℕ) : (⌊x / (d : ℝ)⌋ : ℝ) = ((n / d : ℕ) : ℝ) := by
    rw [← natCast_floor_eq_intCast_floor (div_nonneg hx0 (Nat.cast_nonneg d)),
      Nat.floor_div_natCast]
  have hsum : (∑ d ∈ sourceSupport J, repairedWeight J o e d * (n / d : ℕ)) =
      ∑ d ∈ Ioc 0 n, (ArithmeticFunction.moebius d : ℝ) * (n / d : ℕ) := by
    calc
      _ = ∑ d ∈ Ioc 0 n, repairedWeight J o e d * (n / d : ℕ) := by
        symm
        apply sum_subset
        · intro d hd
          have hd' := mem_Ioc.mp hd
          apply mem_Ioc.mpr
          exact ⟨hd'.1, by omega⟩
        · intro d hd hdn
          have hd' : 0 < d ∧ d ≤ 2 * J := mem_Ioc.mp hd
          have hnd : n < d := by
            simp only [mem_Ioc, not_and] at hdn
            exact lt_of_not_ge (hdn hd'.1)
          simp [Nat.div_eq_of_lt hnd]
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        have hd' := mem_Ioc.mp hd
        rw [repairedWeight_prefix J d o e hd'.1 (hd'.2.trans hnJ)]
  unfold residual
  simp_rw [hfloor]
  rw [hsum, moebius_floor_sum n hn]
  ring

/-- Balance converts the actual floor source to a bounded fractional-part source. -/
theorem residual_eq_fract (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) (x : ℝ) :
    residual J o e x = 1 + ∑ d ∈ sourceSupport J,
      repairedWeight J o e d * Int.fract (x / (d : ℝ)) := by
  have hscaled : (∑ d ∈ sourceSupport J, repairedWeight J o e d * (x / (d : ℝ))) =
      x * ∑ d ∈ sourceSupport J, repairedWeight J o e d / (d : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  simp only [Int.fract, mul_sub, sum_sub_distrib]
  rw [hscaled, repaired_moment_eq_zero J o e hJ heven]
  unfold residual
  ring

/-- A finite explicit bound, uniform over the entire real line for each source. -/
theorem residual_abs_le (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) (x : ℝ) :
    |residual J o e x| ≤ 1 + ∑ d ∈ sourceSupport J, |repairedWeight J o e d| := by
  rw [residual_eq_fract J o e hJ heven x]
  calc
    _ ≤ |(1 : ℝ)| + |∑ d ∈ sourceSupport J,
        repairedWeight J o e d * Int.fract (x / (d : ℝ))| := abs_add_le _ _
    _ ≤ 1 + ∑ d ∈ sourceSupport J,
        |repairedWeight J o e d * Int.fract (x / (d : ℝ))| := by
      simpa only [abs_one] using
        add_le_add (le_refl (1 : ℝ)) (abs_sum_le_sum_abs _ _)
    _ ≤ 1 + ∑ d ∈ sourceSupport J, |repairedWeight J o e d| := by
      apply add_le_add (le_refl (1 : ℝ))
      apply sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (x / (d : ℝ)))]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Int.fract_lt_one (x / (d : ℝ))).le
          (abs_nonneg (repairedWeight J o e d))

/-- The factorial common period is a period of the actual residual. -/
theorem residual_periodic (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    Function.Periodic (residual J o e) (commonPeriod J : ℝ) := by
  intro x
  rw [residual_eq_fract J o e hJ heven, residual_eq_fract J o e hJ heven]
  congr 1
  apply sum_congr rfl
  intro d hd
  have hd' : 0 < d ∧ d ≤ 2 * J := mem_Ioc.mp hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd'.1.ne'
  have hdiv := source_dvd_commonPeriod J d hd
  have hmul : (commonPeriod J : ℝ) = ((commonPeriod J / d : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  have harg : (x + (commonPeriod J : ℝ)) / (d : ℝ) =
      x / (d : ℝ) + (commonPeriod J / d : ℕ) := by
    rw [hmul]
    field_simp [hd0]
  rw [harg, Int.fract_add_natCast]

private theorem sum_range_real_id (n : ℕ) :
    (∑ k ∈ range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem sum_fract_one_period (d : ℕ) (hd : 0 < d) :
    (∑ k ∈ range d, Int.fract ((k : ℝ) / (d : ℝ))) = ((d : ℝ) - 1) / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ = ∑ k ∈ range d, (k : ℝ) / (d : ℝ) := by
      apply sum_congr rfl
      intro k hk
      apply Int.fract_eq_self.mpr
      refine ⟨by positivity, ?_⟩
      apply (div_lt_one hd0).mpr
      exact_mod_cast mem_range.mp hk
    _ = ((d : ℝ) - 1) / 2 := by
      rw [← sum_div_const, sum_range_real_id]
      field_simp [hd0.ne']

private theorem sum_fract_mul_period (d m : ℕ) (hd : 0 < d) :
    (∑ k ∈ range (d * m), Int.fract ((k : ℝ) / (d : ℝ))) =
      (m : ℝ) * (((d : ℝ) - 1) / 2) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hsum : (∑ k ∈ range d, Int.fract (((d * m + k : ℕ) : ℝ) / (d : ℝ))) =
        ∑ k ∈ range d, Int.fract ((k : ℝ) / (d : ℝ)) := by
      apply sum_congr rfl
      intro k hk
      have harg : (((d * m + k : ℕ) : ℝ) / (d : ℝ)) =
          (k : ℝ) / (d : ℝ) + (m : ℝ) := by
        push_cast
        field_simp [hd0]
        ring
      rw [harg, Int.fract_add_natCast]
    rw [hsum, sum_fract_one_period d hd]
    push_cast
    ring

/-- Exact fractional-part sum over any positive-integer common period. -/
theorem sum_fract_common_period (P d : ℕ) (hd : 0 < d) (hdP : d ∣ P) :
    (∑ k ∈ range P, Int.fract ((k : ℝ) / (d : ℝ))) =
      (P : ℝ) / 2 - (P : ℝ) / (2 * (d : ℝ)) := by
  obtain ⟨m, rfl⟩ := hdP
  rw [sum_fract_mul_period d m hd]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp [hd0]

/-- Both repaired moment equations imply exact zero mean over the actual period. -/
theorem residual_integer_mean_zero (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    (∑ k ∈ range (commonPeriod J), residual J o e (k : ℝ)) = 0 := by
  have hdouble : (∑ k ∈ range (commonPeriod J), ∑ d ∈ sourceSupport J,
      repairedWeight J o e d * Int.fract ((k : ℝ) / (d : ℝ))) =
      (commonPeriod J : ℝ) / 2 * (∑ d ∈ sourceSupport J, repairedWeight J o e d) -
      (commonPeriod J : ℝ) / 2 * (∑ d ∈ sourceSupport J, repairedWeight J o e d / (d : ℝ)) := by
    rw [sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hd' : 0 < d ∧ d ≤ 2 * J := mem_Ioc.mp hd
    rw [← mul_sum, sum_fract_common_period (commonPeriod J) d hd'.1
      (source_dvd_commonPeriod J d hd)]
    ring
  simp_rw [residual_eq_fract J o e hJ heven]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hdouble,
    repaired_sum_eq_neg_two J o e hJ heven, repaired_moment_eq_zero J o e hJ heven]
  ring

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

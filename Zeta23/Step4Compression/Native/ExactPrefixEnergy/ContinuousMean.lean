import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Residual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous mean of the actual residual

The floor residual is integrated over its actual integer period. The proof uses
every unit cell of that period and the previously proved discrete mean identity.
It also records integrability, so the zero integral cannot arise from the
default value of a nonintegrable Bochner integral.
-/

noncomputable section

open Finset MeasureTheory
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem residual_intervalIntegrable_unit_cell (J : ℕ) (o e : ℝ) (k : ℕ) :
    IntervalIntegrable (residual J o e) volume (k : ℝ) ((k : ℝ) + 1) := by
  apply (intervalIntegrable_const (c := residual J o e (k : ℝ))).congr_uIoo
  intro x hx
  rw [Set.uIoo_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hx
  exact (residual_unit_cell J o e k x hx.1.le hx.2).symm

theorem residual_integral_unit_cell (J : ℕ) (o e : ℝ) (k : ℕ) :
    (∫ x in (k : ℝ)..(k : ℝ) + 1, residual J o e x) =
      residual J o e (k : ℝ) := by
  calc
    _ = ∫ _x in (k : ℝ)..(k : ℝ) + 1, residual J o e (k : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      exact residual_unit_cell J o e k x hx.1.le hx.2
    _ = _ := by simp

theorem residual_intervalIntegrable_zero_nat (J N : ℕ) (o e : ℝ) :
    IntervalIntegrable (residual J o e) volume 0 (N : ℝ) := by
  simpa only [Nat.cast_zero] using
    (IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ))
      (n := N) (fun k _ => by
        simpa only [Nat.cast_add, Nat.cast_one] using
          residual_intervalIntegrable_unit_cell J o e k))

theorem residual_integral_zero_nat (J N : ℕ) (o e : ℝ) :
    (∫ x in (0 : ℝ)..(N : ℝ), residual J o e x) =
      ∑ k ∈ range N, residual J o e (k : ℝ) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := residual J o e) (μ := volume) (a := fun k : ℕ => (k : ℝ))
    (n := N) (fun k _ => by
      simpa only [Nat.cast_add, Nat.cast_one] using
        residual_intervalIntegrable_unit_cell J o e k)
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one,
    residual_integral_unit_cell] using h.symm

/-- The mean is over the real interval of the actual common period. -/
theorem residual_period_mean_zero (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    (∫ x in (0 : ℝ)..(commonPeriod J : ℝ), residual J o e x) = 0 := by
  rw [residual_integral_zero_nat, residual_integer_mean_zero J o e hJ heven]

/-- All-scale A04 contract, including integrability and the continuous mean. -/
theorem residual_prefix_periodic_bounded (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    (∀ x : ℝ, 1 ≤ x → x < (J : ℝ) + 1 → residual J o e x = 0) ∧
    (∀ x : ℝ, |residual J o e x| ≤
      1 + ∑ d ∈ sourceSupport J, |repairedWeight J o e d|) ∧
    Function.Periodic (residual J o e) (commonPeriod J : ℝ) ∧
    IntervalIntegrable (residual J o e) volume 0 (commonPeriod J : ℝ) ∧
    (∫ x in (0 : ℝ)..(commonPeriod J : ℝ), residual J o e x) = 0 := by
  exact ⟨fun x hx hxJ => residual_prefix J o e x hx hxJ,
    residual_abs_le J o e hJ heven, residual_periodic J o e hJ heven,
    residual_intervalIntegrable_zero_nat J (commonPeriod J) o e,
    residual_period_mean_zero J o e hJ heven⟩

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

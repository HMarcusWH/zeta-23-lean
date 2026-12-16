import Zeta23.Step4Compression.Native.TensorComparison.Digits.FiniteIdentities
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Finite algebra in the Dwork reduction

The all-exponent remainder and slope comparison are the arithmetic
calculation in ERH §9.2.3. The second identity separates the formal
Frobenius difference from its congruence error. Neither statement assumes
an integrality theorem for the Artin–Hasse exponential or a tensor price.
-/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.TensorComparison.Pressure

variable {R : Type*} [CommRing R]

/-- Exact positive-remainder expansion, with `j = n+2`. -/
theorem dwork_remainder_sum (p : R) (n : ℕ) :
    p ^ (n + 2) - 1 - ((n + 2 : ℕ) : R) * (p - 1) -
      p ^ n * (p - 1) ^ 2 =
        (p - 1) * ∑ i ∈ Finset.range n, ((2 * p - 1) * p ^ i - 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

theorem dwork_remainder_nonneg (p : ℝ) (hp : 2 ≤ p) (n : ℕ) :
    0 ≤ p ^ (n + 2) - 1 - ((n + 2 : ℕ) : ℝ) * (p - 1) -
      p ^ n * (p - 1) ^ 2 := by
  rw [dwork_remainder_sum]
  apply mul_nonneg (by linarith)
  apply Finset.sum_nonneg
  intro i hi
  have hpi : 1 ≤ p ^ i := one_le_pow₀ (by linarith : 1 ≤ p)
  have hmul := mul_le_mul (by linarith : (1 : ℝ) ≤ 2 * p - 1)
    hpi (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ 2 * p - 1)
  simpa using sub_nonneg.mpr (by simpa using hmul : 1 ≤ (2 * p - 1) * p ^ i)

/-- The precise Dwork slope at every exponent `j ≥ 2`. -/
theorem dwork_all_exponent_slope (p : ℝ) (hp : 2 ≤ p) (n : ℕ) :
    p ^ (n + 2) * (p - 1) / p ^ 2 ≤
      (p ^ (n + 2) - 1) / (p - 1) - ((n + 2 : ℕ) : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpne : p ≠ 0 := ne_of_gt hp0
  have heq : p ^ (n + 2) * (p - 1) / p ^ 2 = p ^ n * (p - 1) := by
    rw [pow_add]
    field_simp
  rw [heq, le_sub_iff_add_le, le_div_iff₀ hp1]
  nlinarith [dwork_remainder_nonneg p hp n]

/-- Formal Frobenius phase splitting, for every natural exponent. -/
theorem frobenius_phase_split (p : ℕ) (s x y z : R) :
    s * x * y - (s * x * y) ^ p + s ^ p * (x ^ p - z) * y ^ p =
      s * x * y - s ^ p * z * y ^ p := by
  simp only [mul_pow]
  ring

/-- The row-pair translation identity used to add two certified tags. -/
theorem paired_row_translation (a b : ℕ) (s x y u v : R) :
    -(u - s ^ a * x) * (v - s ^ b * y) + s ^ (a + b) * x * y =
      -u * v + s ^ a * x * v + s ^ b * y * u := by
  rw [pow_add]
  ring

end Zeta23.Step4Compression.Native.TensorComparison.Pressure

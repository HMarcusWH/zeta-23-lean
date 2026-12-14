import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quantitative scalar obstruction for the actual selected-family
uniform-clearance construction. The arithmetic specialization is separate.
This module supplies neither a local-index lower bound nor an RH supplier. -/

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus

/-- Retaining at least half the rows cannot make a uniformly charged
clearance of size `(L^41 - 1) * B` fit the selected cap. The gap is larger
than `L^39`, with the local logarithmic norm factor retained. -/
theorem selected_clearance_scalar_gap (L d n B h ell ellp : ℝ)
    (hL : 64 ≤ L) (hd : 0 < d) (hn : d / 2 ≤ n) (hB : 0 < B)
    (hh : (L ^ 41 - 1) * B < h) (hell : ell ≤ 3 * L) (hellp : 1 ≤ ellp) :
    (5 * d * ell * B) * L ^ 39 < n * h * ellp := by
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h40 : 1 ≤ L ^ 40 := one_le_pow₀ hL1
  have h40pos : 0 < L ^ 40 := lt_of_lt_of_le zero_lt_one h40
  have h64 : 64 * L ^ 40 ≤ L ^ 41 := by
    calc
      _ ≤ L * L ^ 40 := mul_le_mul_of_nonneg_right hL h40pos.le
      _ = _ := by ring
  have hgap : 30 * L ^ 40 < L ^ 41 - 1 := by
    nlinarith only [h40, h64]
  have hclear : 30 * L ^ 40 * B < h :=
    (mul_lt_mul_of_pos_right hgap hB).trans hh
  have hhpos : 0 < h := (by positivity : 0 < 30 * L ^ 40 * B).trans hclear
  have hnpos : 0 < n := (by positivity : 0 < d / 2).trans_le hn
  have hcap : (5 * d * ell * B) * L ^ 39 ≤ (5 * d * (3 * L) * B) * L ^ 39 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell (by positivity)) hB.le)
      (pow_nonneg hL0 _)
  calc
    _ ≤ (5 * d * (3 * L) * B) * L ^ 39 := hcap
    _ = (d / 2) * (30 * L ^ 40 * B) := by ring
    _ < (d / 2) * h := mul_lt_mul_of_pos_left hclear (by positivity)
    _ ≤ n * h := mul_le_mul_of_nonneg_right hn hhpos.le
    _ ≤ n * h * ellp := le_mul_of_one_le_right (mul_nonneg hnpos.le hhpos.le) hellp

end Zeta23Arithmetic.Research.Step4Compression.S34Plus

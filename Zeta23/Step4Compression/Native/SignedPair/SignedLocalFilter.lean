import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Step4.SignedLocalFilter

/-- The shifted Chebyshev polynomial T₂(2z − 1) is bounded by one on the unit interval. -/
theorem chebyshev_abs_le_one {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    |8 * z ^ 2 - 8 * z + 1| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (2 * z - 1)]
  · nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr hz₁)]

/-- Every finite signed collection on [0,1] obeys the same three-moment bound. -/
theorem three_moment_bound {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) :
    |8 * (∑ i ∈ s, w i * (z i) ^ 2) - 8 * (∑ i ∈ s, w i * z i) + ∑ i ∈ s, w i| ≤
      ∑ i ∈ s, |w i| := by
  have expand :
      8 * (∑ i ∈ s, w i * (z i) ^ 2) - 8 * (∑ i ∈ s, w i * z i) + ∑ i ∈ s, w i =
        ∑ i ∈ s, w i * (8 * (z i) ^ 2 - 8 * z i + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [expand]
  calc
    _ ≤ ∑ i ∈ s, |w i * (8 * (z i) ^ 2 - 8 * z i + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left
        (chebyshev_abs_le_one (hz i hi).1 (hz i hi).2) (abs_nonneg (w i))

/-- Zero mass and zero first moment force eight times the absolute second moment in variation. -/
theorem second_moment_cost {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1)
    (h₀ : ∑ i ∈ s, w i = 0) (h₁ : ∑ i ∈ s, w i * z i = 0) :
    8 * |∑ i ∈ s, w i * (z i) ^ 2| ≤ ∑ i ∈ s, |w i| := by
  simpa [h₀, h₁, abs_mul] using three_moment_bound s w z hz

/-- An admissible three-point collection attains the lower bound at unit second moment. -/
theorem sharp_three_nodes :
    let z : Fin 3 → ℝ := ![0, 1/2, 1]
    let w : Fin 3 → ℝ := ![2, -4, 2]
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (∑ i, w i) = 0 ∧ (∑ i, w i * z i) = 0 ∧
      (∑ i, w i * (z i) ^ 2) = 1 ∧ (∑ i, |w i|) = 8 := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

end Step4.SignedLocalFilter

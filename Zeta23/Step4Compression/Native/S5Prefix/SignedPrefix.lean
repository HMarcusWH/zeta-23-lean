import Zeta23.Step4Compression.Common.Definitions

namespace Zeta23.Step4Compression.Native.S5Prefix
open Zeta23.Step4Compression.Common
open scoped BigOperators

theorem prefix_succ (a : ℕ → ℝ) (n : ℕ) :
    «prefix» a (n + 1) = «prefix» a n + a n := by
  simp [«prefix», Finset.sum_range_succ]

/-- Free terminal weight; it cancels in the identity. -/
theorem finite_abel_identity (a v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i * v i) =
      «prefix» a n * v n +
        ∑ i ∈ Finset.range n, «prefix» a (i + 1) * (v i - v (i + 1)) := by
  induction n with
  | zero => simp [«prefix»]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, prefix_succ]
    ring

/-- S5.P02 for a nonempty finite sequence indexed 0,...,n.
The final weight is v(n), not an invented term outside the sequence. -/
theorem finite_abel_prefix_max_bound (a v : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (_hB : 0 ≤ B) (hv : 0 ≤ v n) (hm : ∀ i < n, v (i + 1) ≤ v i)
    (hp : ∀ k ≤ n + 1, |«prefix» a k| ≤ B) :
    ((∑ i ∈ Finset.range (n + 1), a i * v i) =
      «prefix» a (n + 1) * v n +
        ∑ i ∈ Finset.range n, «prefix» a (i + 1) * (v i - v (i + 1))) ∧
    |∑ i ∈ Finset.range (n + 1), a i * v i| ≤ B * v 0 := by
  have heq : (∑ i ∈ Finset.range (n + 1), a i * v i) =
      «prefix» a (n + 1) * v n +
        ∑ i ∈ Finset.range n, «prefix» a (i + 1) * (v i - v (i + 1)) := by
    rw [Finset.sum_range_succ, finite_abel_identity a v n, prefix_succ]
    ring
  refine ⟨heq, ?_⟩
  have hs : ∀ k ≤ n,
      |∑ i ∈ Finset.range k, «prefix» a (i + 1) * (v i - v (i + 1))| ≤
        B * (v 0 - v k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_le hk
      have hdiff : 0 ≤ v k - v (k + 1) := sub_nonneg.mpr (hm k hk')
      have ha := ih (Nat.le_of_lt hk')
      have hb := mul_le_mul_of_nonneg_right (hp (k + 1) (hk.trans (Nat.le_succ n))) hdiff
      rw [Finset.sum_range_succ]
      calc
        |(∑ i ∈ Finset.range k, «prefix» a (i + 1) * (v i - v (i + 1))) +
            «prefix» a (k + 1) * (v k - v (k + 1))| ≤
          |∑ i ∈ Finset.range k, «prefix» a (i + 1) * (v i - v (i + 1))| +
          |«prefix» a (k + 1) * (v k - v (k + 1))| := abs_add_le _ _
        _ ≤ B * (v 0 - v k) + B * (v k - v (k + 1)) := by
          rw [abs_mul, abs_of_nonneg hdiff]
          exact add_le_add ha hb
        _ = B * (v 0 - v (k + 1)) := by ring
  rw [heq]
  calc
    |«prefix» a (n + 1) * v n +
      ∑ i ∈ Finset.range n, «prefix» a (i + 1) * (v i - v (i + 1))| ≤
      |«prefix» a (n + 1) * v n| +
        |∑ i ∈ Finset.range n, «prefix» a (i + 1) * (v i - v (i + 1))| := abs_add_le _ _
    _ ≤ B * v n + B * (v 0 - v n) := by
      rw [abs_mul, abs_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_right (hp _ le_rfl) hv) (hs n le_rfl)
    _ = B * v 0 := by ring

theorem finite_abel_empty (a v : ℕ → ℝ) :
    (∑ i ∈ Finset.range 0, a i * v i) = 0 := by simp

end Zeta23.Step4Compression.Native.S5Prefix

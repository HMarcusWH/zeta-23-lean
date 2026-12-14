import Zeta23.Step4Compression.Native.RoughSurvivor.RoughSquarefree

/-! The exact finite prime balance before any bounds are applied to the
proper prime powers, short-divisor term, or either residual sector. -/

noncomputable section
open scoped BigOperators Classical
namespace Step4.RoughSquarefree

theorem weighted_vonMangoldt_prime_and_proper_powers (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ S with n.Prime, w n * Real.log (n : ℝ)) +
      (∑ n ∈ S with IsPrimePow n ∧ ¬ n.Prime, w n * ArithmeticFunction.vonMangoldt n) := by
  classical
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hpp : IsPrimePow n
    · simp [hp, hpp]
    · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

/-- Exact signed balance for every finite set, real weight and positive short
cutoff. In the last term on the left, the unit contributes zero. -/
theorem weighted_prime_rough_balance (S : Finset ℕ) (w : ℕ → ℝ)
    {D : ℕ} (hD : 1 ≤ D) :
    (∑ n ∈ S with n.Prime, w n * Real.log (n : ℝ)) +
      (∑ n ∈ S with IsPrimePow n ∧ ¬ n.Prime, w n * ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ S with Squarefree n ∧ Rough D n ∧ ¬ n.Prime, w n * Real.log (n : ℝ)) =
    (∑ n ∈ S, w n * short D n) +
      (∑ n ∈ S with ¬ Squarefree n, w n * long D n) +
      (∑ n ∈ S with Squarefree n ∧ ¬ Rough D n, w n * long D n) := by
  classical
  rw [← weighted_vonMangoldt_prime_and_proper_powers]
  have hsum : (∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ S, w n * short D n) + (∑ n ∈ S, w n * long D n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [← mul_add, short_add_long]
  rw [hsum, weighted_long_decomposition S w hD]
  ring

end Step4.RoughSquarefree

#print axioms Step4.RoughSquarefree.weighted_vonMangoldt_prime_and_proper_powers
#print axioms Step4.RoughSquarefree.weighted_prime_rough_balance

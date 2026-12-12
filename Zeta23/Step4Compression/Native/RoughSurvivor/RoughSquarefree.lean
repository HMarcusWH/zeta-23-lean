import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

/-! Exact finite decomposition of the genuine Möbius–log convolution.
The real weights can include normalization and an aperture kernel of either sign.
The correction sectors below are sums, without any estimate on their size. -/

noncomputable section
open scoped BigOperators Classical
namespace Step4.RoughSquarefree

/-- Every prime divisor is strictly larger than the inclusive short cutoff. -/
def Rough (D n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → D < p

def short (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with d ≤ D,
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

def long (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with D < d,
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

theorem short_add_long (D n : ℕ) :
    short D n + long D n = ArithmeticFunction.vonMangoldt n := by
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply]
  rw [Nat.sum_divisorsAntidiagonal
    (fun i j => (ArithmeticFunction.moebius i : ℝ) * Real.log (j : ℝ))]
  unfold short long
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D)
      (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)))

theorem short_eq_log_of_rough {D n : ℕ} (hD : 1 ≤ D) (hn : n ≠ 0)
    (hrough : Rough D n) : short D n = Real.log (n : ℝ) := by
  have hfilter : n.divisors.filter (fun d => d ≤ D) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hsmall⟩
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hdn : d ≠ 0 := fun h => hn (by simpa [h] using hd)
      exact (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hdn) hpd).trans hsmall))
        (hrough p hp (dvd_trans hpd hd))
    · rintro rfl
      exact ⟨⟨one_dvd _, hn⟩, hD⟩
  simp [short, hfilter]

theorem long_eq_neg_log_of_rough_squarefree_composite {D n : ℕ}
    (hD : 1 ≤ D) (hrough : Rough D n) (hs : Squarefree n) (hn : ¬ n.Prime) :
    long D n = -Real.log (n : ℝ) := by
  have hz : ArithmeticFunction.vonMangoldt n = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun hpp => hn (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, hpp⟩))
  have h := short_add_long D n
  rw [short_eq_log_of_rough hD hs.ne_zero hrough, hz] at h
  exact eq_neg_of_add_eq_zero_right h

theorem long_eq_zero_of_rough_prime {D p : ℕ} (hD : 1 ≤ D)
    (hrough : Rough D p) (hp : p.Prime) : long D p = 0 := by
  have h := short_add_long D p
  rw [short_eq_log_of_rough hD hp.ne_zero hrough,
    ArithmeticFunction.vonMangoldt_apply_prime hp] at h
  exact add_eq_left.mp h

/-- Both discarded-looking sectors are kept at their actual signed values.
The last sum contains only rough squarefree composites. The index 1, if
present, contributes zero because `Real.log 1 = 0`. -/
theorem weighted_long_decomposition (S : Finset ℕ) (w : ℕ → ℝ)
    {D : ℕ} (hD : 1 ≤ D) :
    (∑ n ∈ S, w n * long D n) =
      (∑ n ∈ S with ¬ Squarefree n, w n * long D n) +
      (∑ n ∈ S with Squarefree n ∧ ¬ Rough D n, w n * long D n) -
      (∑ n ∈ S with Squarefree n ∧ Rough D n ∧ ¬ n.Prime,
        w n * Real.log (n : ℝ)) := by
  classical
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hs : Squarefree n
  · by_cases hr : Rough D n
    · by_cases hp : n.Prime
      · simp [hs, hr, hp, long_eq_zero_of_rough_prime hD hr hp]
      · simp [hs, hr, hp, long_eq_neg_log_of_rough_squarefree_composite hD hr hs hp]
    · simp [hs, hr]
  · simp [hs]

end Step4.RoughSquarefree

#print axioms Step4.RoughSquarefree.short_add_long
#print axioms Step4.RoughSquarefree.short_eq_log_of_rough
#print axioms Step4.RoughSquarefree.long_eq_neg_log_of_rough_squarefree_composite
#print axioms Step4.RoughSquarefree.long_eq_zero_of_rough_prime
#print axioms Step4.RoughSquarefree.weighted_long_decomposition

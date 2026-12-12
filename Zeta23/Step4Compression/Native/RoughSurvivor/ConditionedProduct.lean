import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators

namespace OPICA.Step4.ConditionedProduct

def label (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

noncomputable def baseMass (P : Finset ℕ) : ℝ := ∏ p ∈ P, (p : ℝ) / (p + 1)

noncomputable def atom (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (p + 1 : ℝ)⁻¹) * ∏ p ∈ P \ S, (p : ℝ) / (p + 1)

/-- Multiplying an independent Bernoulli atom by its integer label removes its full tilt. -/
theorem atom_mul_label {P S : Finset ℕ} (h : S ⊆ P) :
    atom P S * (label S : ℝ) = baseMass P := by
  unfold atom baseMass label
  push_cast
  calc
    _ = (∏ p ∈ P \ S, (p : ℝ) / (p+1)) *
        ((∏ p ∈ S, ((p : ℝ)+1)⁻¹) * ∏ p ∈ S, (p : ℝ)) := by rw [mul_comm (∏ p ∈ S, ((p : ℝ)+1)⁻¹) _, mul_assoc]
    _ = (∏ p ∈ P \ S, (p : ℝ) / (p+1)) * ∏ p ∈ S, (p : ℝ) / (p+1) := by
      rw [← Finset.prod_mul_distrib]
      simp only [div_eq_mul_inv, mul_comm]
    _ = _ := Finset.prod_sdiff h

theorem atom_eq_baseMass_div_label {P S : Finset ℕ} (h : S ⊆ P)
    (hprime : ∀ p ∈ S, Nat.Prime p) : atom P S = baseMass P / (label S : ℝ) := by
  apply (eq_div_iff _).2 (atom_mul_label h)
  exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero : label S ≠ 0)

/-- Each member of a filtered family is counted once. No positive event mass is assumed. -/
theorem family_reweight (P : Finset ℕ) (family : Finset (Finset ℕ))
    (hf : ∀ S ∈ family, S ⊆ P) (test : Finset ℕ → ℝ) :
    (∑ S ∈ family, atom P S * (label S : ℝ) * test S) = baseMass P * ∑ S ∈ family, test S := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => by rw [atom_mul_label (hf S hS)]

theorem primes_recovered {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    (label S).primeFactors = S := Nat.primeFactors_prod h

/-- The pushforward recovers any finite set of actual squarefree labels, with signed real tests. -/
theorem squarefree_rows_reweight (P rows : Finset ℕ)
    (hsq : ∀ n ∈ rows, Squarefree n) (hsupp : ∀ n ∈ rows, n.primeFactors ⊆ P)
    (test : ℕ → ℝ) :
    (∑ S ∈ rows.image Nat.primeFactors, atom P S * (label S : ℝ) * test (label S)) =
      baseMass P * ∑ n ∈ rows, test n := by
  rw [Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [atom_mul_label (hsupp n hn), show label n.primeFactors = n from
      Nat.prod_primeFactors_of_squarefree (hsq n hn)]
  · intro n hn m hm h
    calc
      n = label n.primeFactors := (Nat.prod_primeFactors_of_squarefree (hsq n hn)).symm
      _ = label m.primeFactors := congrArg label h
      _ = m := Nat.prod_primeFactors_of_squarefree (hsq m hm)

end OPICA.Step4.ConditionedProduct

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Injectivity of the oriented ordinary-prime ratio and separation in real ratio space. -/

namespace Step4.PrimeRatioSeparation

/-- The denominators and the first numerator are primes. The second numerator
can be any natural number. The distinctness condition removes unit ratios. -/
theorem prime_pair_unique {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (h : q * r = s * p) : p = r ∧ q = s := by
  have hprod : p ∣ q * r := h ▸ dvd_mul_left p s
  have hnot : ¬p ∣ q := fun hd => hpq ((Nat.dvd_prime_two_le hq hp.two_le).mp hd)
  have hpr := (Nat.dvd_prime_two_le hr hp.two_le).mp ((hp.dvd_mul.mp hprod).resolve_left hnot)
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos h⟩

/-- Distinct signed rational values differ by at least the reciprocal product
of their positive denominators, even for unreduced representations. -/
theorem fraction_gap {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hne : (a : ℝ) / b ≠ (c : ℝ) / d) :
    1 / ((b : ℝ) * d) ≤ |(a : ℝ) / b - (c : ℝ) / d| := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : a * (d : ℤ) ≠ c * (b : ℤ) := by
    intro h
    apply hne
    apply (div_eq_div_iff hb'.ne' hd'.ne').mpr
    exact_mod_cast h
  have hdet : (1 : ℝ) ≤ |(a : ℝ) * d - (c : ℝ) * b| := by
    rcases lt_or_gt_of_ne hc with h | h
    · have hi : a * (d : ℤ) + 1 ≤ c * (b : ℤ) := by omega
      have hv : (a : ℝ) * d + 1 ≤ (c : ℝ) * b := by exact_mod_cast hi
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hi : c * (b : ℤ) + 1 ≤ a * (d : ℤ) := by omega
      have hv : (c : ℝ) * b + 1 ≤ (a : ℝ) * d := by exact_mod_cast hi
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [div_sub_div _ _ hb'.ne' hd'.ne', abs_div, abs_of_pos (mul_pos hb' hd')]
  rw [mul_comm (b : ℝ) (c : ℝ)]
  exact div_le_div_of_nonneg_right hdet (mul_pos hb' hd').le

theorem fraction_gap_of_denominators_le {a c : ℤ} {b d : ℕ} {X : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hbX : (b : ℝ) ≤ X) (hdX : (d : ℝ) ≤ X)
    (hne : (a : ℝ) / b ≠ (c : ℝ) / d) :
    1 / X ^ 2 ≤ |(a : ℝ) / b - (c : ℝ) / d| := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_trans _ (fraction_gap hb hd hne)
  apply one_div_le_one_div_of_le (mul_pos hb' hd')
  rw [pow_two]
  exact mul_le_mul hbX hdX hd'.le (hb'.le.trans hbX)

/-- The actual ratio is q/p and its comparison ratio is s/r. -/
theorem distinct_prime_pairs_gap {p q r s : ℕ} {X : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hpX : (p : ℝ) ≤ X) (hrX : (r : ℝ) ≤ X) (hpair : ¬(p = r ∧ q = s)) :
    1 / X ^ 2 ≤ |(q : ℝ) / p - (s : ℝ) / r| := by
  have hne : (q : ℝ) / p ≠ (s : ℝ) / r := by
    intro heq
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne_zero
    have hc := (div_eq_div_iff hp' hr').mp heq
    exact hpair (prime_pair_unique hp hq hr hpq.ne (by exact_mod_cast hc))
  simpa only [Int.cast_natCast] using
    fraction_gap_of_denominators_le (a := (q : ℤ)) (c := (s : ℤ))
      hp.pos hr.pos hpX hrX (by simpa only [Int.cast_natCast] using hne)

#print axioms prime_pair_unique
#print axioms fraction_gap
#print axioms fraction_gap_of_denominators_le
#print axioms distinct_prime_pairs_gap

end Step4.PrimeRatioSeparation

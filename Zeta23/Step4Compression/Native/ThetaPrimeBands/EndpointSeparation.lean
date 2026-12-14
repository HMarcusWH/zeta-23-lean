import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational endpoint separation by actual prime arithmetic

The nonzero cross numerator is proved using primality and divisibility. It
does not assume distinct endpoints: coincident endpoints are covered by the
same theorem. Positive bounded denominators turn the nonzero integer into a
quantitative spacing bound. A final lemma excludes two distinct primes near
any two such endpoints when the printed separation margin is satisfied.

The input nondivisibility and denominator bounds must still be proved for
the entire lifted mesh. This module does not claim that mesh construction,
the expectation error estimate, or the all-dilation probability argument.
-/

namespace Zeta23.Step4Compression.Native.ThetaPrimeBands

/-- The valuation obstruction, including when a/b and c/d are equal. -/
theorem prime_cross_numerator_ne (p p' a b c d : ℕ)
    (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (ha : ¬ p ∣ a) (hd : ¬ p ∣ d) :
    p' * a * d ≠ p * c * b := by
  intro heq
  have hdiv : p ∣ p' * a * d := by
    rw [heq, Nat.mul_assoc]
    exact dvd_mul_right p (c * b)
  rcases hp.dvd_mul.mp hdiv with hpa | hpd
  · rcases hp.dvd_mul.mp hpa with hpp | hpa
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').mp hpp)
    · exact ha hpa
  · exact hd hpd

/-- A nonzero rational cross difference has the exact denominator spacing. -/
theorem rational_cross_spacing (p p' a b c d : ℕ)
    (hb : 0 < b) (hd : 0 < d) (hne : p' * a * d ≠ p * c * b) :
    1 / ((b : ℝ) * d) ≤
      |(p' : ℝ) * ((a : ℝ) / b) - (p : ℝ) * ((c : ℝ) / d)| := by
  let z : ℤ := (p' : ℤ) * a * d - (p : ℤ) * c * b
  have hz : z ≠ 0 := by
    intro hz
    apply hne
    have heq : (p' : ℤ) * a * d = (p : ℤ) * c * b := sub_eq_zero.mp hz
    exact_mod_cast heq
  have hzabs : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hid : (p' : ℝ) * ((a : ℝ) / b) - (p : ℝ) * ((c : ℝ) / d) =
      (z : ℝ) / ((b : ℝ) * d) := by
    dsimp [z]
    push_cast
    field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hb' hd')]
  exact (div_le_div_iff_of_pos_right (mul_pos hb' hd')).mpr hzabs

/-- Uniform denominator bounds yield a uniform cross-difference bound. -/
theorem prime_endpoint_spacing (p p' a b c d : ℕ) (M : ℝ)
    (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (ha : ¬ p ∣ a) (hnd : ¬ p ∣ d) (hb : 0 < b) (hd : 0 < d)
    (hbM : (b : ℝ) ≤ M) (hdM : (d : ℝ) ≤ M) :
    1 / M ^ 2 ≤
      |(p' : ℝ) * ((a : ℝ) / b) - (p : ℝ) * ((c : ℝ) / d)| := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hM : 0 < M := hb'.trans_le hbM
  have hmul : (b : ℝ) * d ≤ M ^ 2 := by
    calc
      (b : ℝ) * d ≤ M * M := mul_le_mul hbM hdM hd'.le hM.le
      _ = M ^ 2 := by ring
  exact (one_div_le_one_div_of_le (mul_pos hb' hd') hmul).trans
    (rational_cross_spacing p p' a b c d hb hd
      (prime_cross_numerator_ne p p' a b c d hp hp' hne ha hnd))

/-- Two nearby scaled primes give the contradictory upper cross bound. -/
theorem near_endpoints_cross_bound (p p' : ℕ) (r E E' ε Z : ℝ)
    (hε : 0 ≤ ε) (hpZ : (p : ℝ) ≤ Z) (hp'Z : (p' : ℝ) ≤ Z)
    (hpE : |r * (p : ℝ) - E| ≤ ε) (hp'E : |r * (p' : ℝ) - E'| ≤ ε) :
    |(p' : ℝ) * E - (p : ℝ) * E'| ≤ 2 * Z * ε := by
  have hid : (p' : ℝ) * E - (p : ℝ) * E' =
      (p : ℝ) * (r * p' - E') - (p' : ℝ) * (r * p - E) := by ring
  rw [hid]
  calc
    |(p : ℝ) * (r * p' - E') - (p' : ℝ) * (r * p - E)| ≤
        |(p : ℝ) * (r * p' - E')| + |(p' : ℝ) * (r * p - E)| :=
      abs_sub _ _
    _ = (p : ℝ) * |r * p' - E'| + (p' : ℝ) * |r * p - E| := by
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p),
        abs_of_nonneg (Nat.cast_nonneg p' : (0 : ℝ) ≤ p')]
    _ ≤ (p : ℝ) * ε + (p' : ℝ) * ε := by
      exact add_le_add (mul_le_mul_of_nonneg_left hp'E (Nat.cast_nonneg p))
        (mul_le_mul_of_nonneg_left hpE (Nat.cast_nonneg p'))
    _ ≤ 2 * Z * ε := by nlinarith

/-- At most one distinct prime can be close, even to coincident endpoints. -/
theorem distinct_primes_not_both_near_endpoints (p p' a b c d : ℕ)
    (r ε Z M : ℝ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (ha : ¬ p ∣ a) (hnd : ¬ p ∣ d) (hb : 0 < b) (hd : 0 < d)
    (hbM : (b : ℝ) ≤ M) (hdM : (d : ℝ) ≤ M)
    (hε : 0 ≤ ε) (hpZ : (p : ℝ) ≤ Z) (hp'Z : (p' : ℝ) ≤ Z)
    (hgap : 2 * Z * ε < 1 / M ^ 2) :
    ¬ (|r * (p : ℝ) - (a : ℝ) / b| ≤ ε ∧
      |r * (p' : ℝ) - (c : ℝ) / d| ≤ ε) := by
  intro hnear
  have hlow := prime_endpoint_spacing p p' a b c d M hp hp' hne ha hnd hb hd hbM hdM
  have hupp := near_endpoints_cross_bound p p' r ((a : ℝ) / b) ((c : ℝ) / d)
    ε Z hε hpZ hp'Z hnear.1 hnear.2
  linarith

end Zeta23.Step4Compression.Native.ThetaPrimeBands

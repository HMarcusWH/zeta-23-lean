import Zeta23Arithmetic.New.Endgame.PrimeError

/-!
# Actual quadratic prime-power coefficients for an allowed selected prime

These identities concern the existing `lambdaClass` source, including its
residue restriction, von Mangoldt weight, and integer-valued quadratic
character. Unramified even powers cancel exactly. At an auxiliary prime
congruent to 9239 modulo 18480, precisely the positive even ramified powers
survive. The prime contribution is twice the logarithm on the allowed
quadratic nonresidues.

The statements do not assume an analytic estimate or a prime supplier.
The finite higher-power counting bound, its centered tail estimate, and the
selected-prime energy upper remain separate paper-level obligations; they
are not asserted as checked consequences by this module.
-/

noncomputable section

open ArithmeticFunction

namespace Zeta23.Step4Compression.Weighted.S1.SelectedPrimePowerArithmetic

private theorem chiK_nat_pow (d : Nat.Primes) (p k : ℕ) :
    chiK (d : ℕ) (p ^ k) = (chiK (d : ℕ) p) ^ k := by
  simpa only [Nat.cast_pow] using
    map_pow (chiK (d : ℕ)) (p : ZMod (d : ℕ)) k

private theorem chiK_prime_dichotomy (d : Nat.Primes) (p : ℕ)
    (hp : Nat.Prime p) (hpd : p ≠ (d : ℕ)) :
    chiK (d : ℕ) p = 1 ∨ chiK (d : ℕ) p = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases chiK_cases (d : ℕ) p with ⟨h, _⟩ | ⟨_, h⟩
  · exact (hpd h).elim
  · exact h

/-- Every unramified even prime power has zero actual source weight.
The exponent zero is included. No parity restriction on the prime d is used. -/
theorem lambdaClass_unramified_even_power
    (d : Nat.Primes) (M p k : ℕ) (hp : Nat.Prime p) (hpd : p ≠ (d : ℕ)) :
    lambdaClass (d : ℕ) M (p ^ (2 * k)) = 0 := by
  have hsq : (chiK (d : ℕ) p) ^ 2 = 1 := by
    rcases chiK_prime_dichotomy d p hp hpd with h | h <;> simp [h]
  have hchi : chiK (d : ℕ) (p ^ (2 * k)) = 1 := by
    rw [chiK_nat_pow, pow_mul, hsq, one_pow]
  simp [lambdaClass, hchi]

/-- For an allowed auxiliary prime, the residue restriction keeps exactly
its positive even powers. The character is zero at all positive powers of d. -/
theorem lambdaClass_ramified_allowed_power
    (d : Nat.Primes) (hd : (d : ZMod 18480) = (9239 : ZMod 18480))
    (k : ℕ) (hk : 0 < k) :
    lambdaClass (d : ℕ) 18480 ((d : ℕ) ^ k) =
      if Even k then Real.log (d : ℝ) else 0 := by
  have hram : chiK (d : ℕ) (d : ℕ) = 0 := by
    rcases chiK_cases (d : ℕ) (d : ℕ) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h rfl).elim
  have hchi : chiK (d : ℕ) ((d : ℕ) ^ k) = 0 := by
    rw [chiK_nat_pow, hram, zero_pow (Nat.ne_of_gt hk)]
  have hLambda : vonMangoldt ((d : ℕ) ^ k) = Real.log (d : ℝ) := by
    rw [vonMangoldt_apply_pow (Nat.ne_of_gt hk), vonMangoldt_apply_prime d.property]
  have hsq : (9239 : ZMod 18480) ^ 2 = 1 := by norm_num
  have hne : (9239 : ZMod 18480) ≠ 1 := by norm_num
  by_cases he : Even k
  · obtain ⟨j, hj⟩ := even_iff_exists_two_mul.mp he
    have hclass : (((d : ℕ) ^ k : ℕ) : ZMod 18480) = 1 := by
      simp only [Nat.cast_pow, hd, hj, pow_mul, hsq, one_pow]
    simp [lambdaClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
      hclass, hchi, hLambda, he]
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
    have hclass : (((d : ℕ) ^ k : ℕ) : ZMod 18480) = (9239 : ZMod 18480) := by
      simp only [Nat.cast_pow, hd, hj, pow_add, pow_mul, hsq, one_pow, pow_one, one_mul]
    simp [lambdaClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
      hclass, hne, he]

/-- The prime input of the actual source is exactly the inert-prime weight
in the residue class one. The allowed congruence excludes the ramified prime
from this prime contribution. -/
theorem lambdaClass_allowed_prime_eq
    (d : Nat.Primes) (hd : (d : ZMod 18480) = (9239 : ZMod 18480))
    (p : ℕ) (hp : Nat.Prime p) :
    lambdaClass (d : ℕ) 18480 p =
      if (p : ZMod 18480) = 1 ∧ legendreSym (d : ℕ) (p : ℤ) = -1
      then 2 * Real.log (p : ℝ) else 0 := by
  by_cases hclass : (p : ZMod 18480) = 1
  · have hpd : p ≠ (d : ℕ) := by
      intro heq
      have hbad : (9239 : ZMod 18480) = 1 := by
        simpa only [heq, hd] using hclass
      norm_num at hbad
    have hleg : legendreSym (d : ℕ) (p : ℤ) = chiK (d : ℕ) p :=
      (chiK_eq_legendreSym (d : ℕ) p).symm
    rcases chiK_prime_dichotomy d p hp hpd with h | h <;>
      simp [lambdaClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
        hclass, hleg, h, vonMangoldt_apply_prime hp, mul_comm]
  · simp [lambdaClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, hclass]

end Zeta23.Step4Compression.Weighted.S1.SelectedPrimePowerArithmetic

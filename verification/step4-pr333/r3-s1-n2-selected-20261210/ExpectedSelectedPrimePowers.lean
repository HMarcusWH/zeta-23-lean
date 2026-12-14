import Zeta23Arithmetic.New.Endgame.PrimeError

/-!
Literal expectations for the actual quadratic prime-source arithmetic.

These propositions are authored during the selected-prime follow-up, before
the corresponding candidate source is written. They are not a pre-investigation
historical specification. The only imported project interface is the existing
`lambdaClass` source, including its quadratic character and von Mangoldt weight.

The actual allowed congruence is written literally. No population predicate,
analytic estimate, prime-power count bound, or supplier premise is assumed.
The sharper cubic counting and centered-tail estimates are paper deductions
in ANALYTIC_INTERFACE.md; they are not represented as checked roots here.
-/

noncomputable section

namespace Verification.Step4.R3S1N2ExpectedSelectedPrimePowers

/-- Every unramified even power has zero actual quadratic weight. The exponent
zero is included: the same character cancellation already makes the term zero. -/
def UnramifiedEvenPowers : Prop :=
  ∀ (d : Nat.Primes) (M p k : ℕ), Nat.Prime p → p ≠ (d : ℕ) →
    lambdaClass (d : ℕ) M (p ^ (2 * k)) = 0

/-- At an allowed auxiliary prime, the residue condition selects precisely
the positive even ramified powers. The positive-exponent premise is essential. -/
def RamifiedAllowedPowers : Prop :=
  ∀ (d : Nat.Primes), (d : ZMod 18480) = (9239 : ZMod 18480) →
    ∀ k : ℕ, 0 < k →
      lambdaClass (d : ℕ) 18480 ((d : ℕ) ^ k) =
        if Even k then Real.log (d : ℝ) else 0

/-- On prime inputs, the actual source is exactly twice the logarithm on the
class-one, quadratic-nonresidue primes, and zero otherwise. The allowed
congruence excludes the ramified prime from the class-one prime contribution. -/
def ActualPrimeTerm : Prop :=
  ∀ (d : Nat.Primes), (d : ZMod 18480) = (9239 : ZMod 18480) →
    ∀ p : ℕ, Nat.Prime p →
      lambdaClass (d : ℕ) 18480 p =
        if (p : ZMod 18480) = 1 ∧ legendreSym (d : ℕ) (p : ℤ) = -1
        then 2 * Real.log (p : ℝ) else 0

end Verification.Step4.R3S1N2ExpectedSelectedPrimePowers

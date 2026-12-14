import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroOccurrences

/-!
Separate expectation source for the closed-eighth restricted range.
The external nonvanishing premise is retained, including the principal-character
exception. Strict beta > 7/8 is required for the coefficient-one conclusion.
These are type challenges and do not supply the analytic input or any proof.
-/

namespace Step4S2ClosedEighthExpected
open Zeta23.OPICATerminal.Weighted Filter
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Weighted.S1
open Zeta23Arithmetic.Research.Step4Compression.Continuation
noncomputable section

def Family003Nonvanishing : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

def GeneralLocationBound : Prop :=
  SevenEighthsNonvanishing → ∀ (d : Nat.Primes), AllowedPrime d →
    ∀ {θ : ℝ}, 1 / 16 ≤ θ → (∀ j, (primeErrorZero d j).re ≤ θ) →
      ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
        |primeError (d : ℕ) 18480 x| ≤ K * x ^ (θ - 1)

def ClosedEighthBound : Prop :=
  SevenEighthsNonvanishing → ∀ (d : Nat.Primes), AllowedPrime d →
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |primeError (d : ℕ) 18480 x| ≤ K * x ^ ((7 : ℝ) / 8 - 1)

def ClosedEighthPopulations : Prop :=
  SevenEighthsNonvanishing →
    (∀ κ : ℝ, 9 / 8 ≤ κ → CountRich {d | Good κ d}) ∧
    (∀ β T : ℝ, 7 / 8 < β → β < 1 → 0 ≤ T →
      ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
        ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1))

def RestrictedSelectedPrime : Prop :=
  SevenEighthsNonvanishing →
    ∀ β T : ℝ, 7 / 8 < β → β < 1 → 0 ≤ T →
      ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
        ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)

end
end Step4S2ClosedEighthExpected

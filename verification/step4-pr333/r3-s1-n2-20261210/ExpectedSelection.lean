import Zeta23.Step4Compression.Weighted.S1.FiniteHorizonExceptions

/-!
Independent literal propositions for the Round 3 actual-energy finite-cutoff
selection criteria. Only the assigned baseline is imported. The cutoff is
chosen before arbitrarily late observation indices; the amplitude is one
fixed positive function of the prime. No candidate declaration is imported
or inspected to produce these propositions. Authored before proof bodies.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1

namespace Verification.Step4.R3S1N2ExpectedSelection

def EventualFiniteGoodInclusion : Prop :=
  ∀ (κ : ℝ) (A : Nat.Primes → ℝ),
    (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (Y : ℕ → ℝ), Tendsto Y atTop atTop → ∀ X : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ d : Nat.Primes,
      (d : ℕ) ≤ X → AllowedPrime d →
      weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ → Good κ d

def CountRichFromRecurrentFiniteCounts : Prop :=
  ∀ (κ : ℝ) (A : Nat.Primes → ℝ),
    (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (Y : ℕ → ℝ), Tendsto Y atTop atTop →
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ B : ℕ,
      ∃ X : ℕ, max B 2 ≤ X ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (X : ℝ) ^ (1 - ε) ≤
          (primeCountBelow {d : Nat.Primes |
            AllowedPrime d ∧ weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ} X : ℝ)) →
    CountRich {d : Nat.Primes | Good κ d}

def MassInfFromRecurrentFiniteDeficits : Prop :=
  ∀ (κ : ℝ) (A : Nat.Primes → ℝ),
    (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (Y : ℕ → ℝ), Tendsto Y atTop atTop →
    (∀ M : ℝ, ∃ X : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      M < (∑ d ∈ finitePrimeLabels X,
          MassWeight {p : Nat.Primes | AllowedPrime p} d) -
        ∑ d ∈ energyBadSnapshot κ A X (Y n),
          Real.log (d.1 : ℝ) / d.1) →
    MassInf {d : Nat.Primes | Good κ d}

end Verification.Step4.R3S1N2ExpectedSelection

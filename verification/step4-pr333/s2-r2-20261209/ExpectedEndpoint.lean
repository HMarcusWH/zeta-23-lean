import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorResidueCancellation

/-! Literal endpoint expectations frozen before the candidate proof bodies.
These are supplemental S2 research fixtures, not original supplier contracts. -/

noncomputable section
open Filter Complex
open scoped Topology
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R2S2EndpointExpected

def ClosedCancellation : Prop :=
  ∀ (hNV : SevenEighthsNonvanishing) (d : Nat.Primes), AllowedPrime d →
    ∀ {θ : ℝ}, (1 : ℝ) / 16 < θ →
      (∀ ρ : ℂ, θ ≤ ρ.re → weightedResidue d ρ = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        |primeError (d : ℕ) 18480 x| ≤ ε * x ^ (θ - 1)

def EighthBoundary : Prop :=
  ∀ (hNV : SevenEighthsNonvanishing) (d : Nat.Primes), AllowedPrime d →
    (∀ ρ : ℂ, ρ.re = (7 : ℝ) / 8 → weightedResidue d ρ = 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |primeError (d : ℕ) 18480 x| ≤ ε * x ^ (-(1 : ℝ) / 8)

def EighthCoefficientOne : Prop :=
  ∀ (hNV : SevenEighthsNonvanishing) (d : Nat.Primes), AllowedPrime d →
    (∀ ρ : ℂ, ρ.re = (7 : ℝ) / 8 → weightedResidue d ρ = 0) →
    ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (-(1 : ℝ) / 8)

end R2S2EndpointExpected

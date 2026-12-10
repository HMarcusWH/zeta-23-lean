import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorClosedEndpoint

/-! Independent literal R3-S2 endpoint budget expectation, frozen before the
candidate proof. The sum groups all signed multiplicities at each actual
complex location before taking the norm. No boundary cancellation hypothesis,
RH/GRH hypothesis, or unproved summability hypothesis is inserted. -/

noncomputable section
open Filter Complex
open scoped Topology
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R3S2BoundaryExpected

def EighthSignedBoundaryBudget : Prop :=
  ∀ (hNV : SevenEighthsNonvanishing) (d : Nat.Primes), AllowedPrime d →
    (∑' ρ : {z : ℂ // 0 < z.re ∧ z.re < 1},
      if ρ.1.re = (7 : ℝ) / 8 then ‖weightedResidue d ρ.1‖ else 0) < 1 →
      ∀ᶠ x : ℝ in atTop,
        primeError (d : ℕ) 18480 x ≤ x ^ (-(1 : ℝ) / 8)

end R3S2BoundaryExpected

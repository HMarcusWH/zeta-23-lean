import Zeta23.Step4Compression.Weighted.S2.Targets

/-! Narrow copy of the pre-frozen selected-cancellation necessity fixture. -/
namespace Step4S2CancellationCoreExpected
open Zeta23.OPICATerminal.Weighted Filter
noncomputable section

def PointwiseSupplier : Prop :=
  ∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)

def SelectedCancellation : Prop :=
  ∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∃ θ : ℝ, 1 / 2 < θ ∧ θ < β ∧
        ∀ ρ : ℂ, θ < ρ.re → weightedResidue d ρ = 0

def Necessity : Prop := PointwiseSupplier → SelectedCancellation

end
end Step4S2CancellationCoreExpected

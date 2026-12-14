import Zeta23.Step4Compression.Weighted.S2.Targets
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimitiveCharacterOrders

/-!
Independent expressions for a single-prime signed-residue criterion.
Frozen from the mathematical signatures before candidate proof-body creation.
The supplier and cancellation propositions below are expanded independently.
No all-prime cancellation, height-uniform prime, or arithmetic proof is assumed.
-/

namespace Step4S2CancellationExpected
open Zeta23.OPICATerminal.Weighted Filter
open Zeta23Arithmetic.Research.Step4Compression.Continuation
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

def Sufficiency : Prop :=
  SevenEighthsNonvanishing → SelectedCancellation → PointwiseSupplier

def Equivalence : Prop :=
  SevenEighthsNonvanishing → (PointwiseSupplier ↔ SelectedCancellation)

end
end Step4S2CancellationExpected

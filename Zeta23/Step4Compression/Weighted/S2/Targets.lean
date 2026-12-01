import Zeta23.OPICATerminal.Analytic.Weighted.WeightedPoleData

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted Filter
noncomputable section

def selected_prime_pointwise_supplier_target : Prop :=
  ∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)

end
end Zeta23.Step4Compression.Weighted.S2

import Zeta23.Step4Compression.Weighted.S2.Targets
import Zeta23.ExceptionalZero.NontrivialZeroConversion

/-!
Narrow support fixtures. S201 and S202 reproduce the statement text from
verification/step4-pr333/expected/WeightedExpected.lean at base 35de178d,
blob e734402c1d91a78a59154b7e8b0c5ef22ad2b414, while omitting its unrelated
NativePrincipal and Heights imports. The original fixture remains unchanged.
-/

namespace Step4S2SupportExpected
open Zeta23.OPICATerminal.Weighted Filter
noncomputable section

def S201 : Prop :=
  ∀ (d : Nat.Primes) (β : ℝ) (ρ : ℂ), AllowedPrime d →
    1 / 2 < β → β < 1 → ρ ∈ Zeta23.zetaZeroConfig.carrier → β < ρ.re →
    TwistsAvoid d β |ρ.im| →
    (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) → False

def S202 : Prop :=
  Zeta23.Step4Compression.Weighted.S2.selected_prime_pointwise_supplier_target →
    RiemannHypothesis

/-- Independently expanded supplier proposition. This definition supplies no proof. -/
def PointwiseSupplier : Prop :=
  ∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)

end
end Step4S2SupportExpected

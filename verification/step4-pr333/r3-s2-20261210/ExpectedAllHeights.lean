import Zeta23.Step4Compression.Weighted.S2.Targets

/-!
Literal R3-S2 expectation, written before the candidate proof module.
The original S2 supplier is expanded independently. The selected prime on
the right precedes every finite height and its eventual real-variable cutoff.
No candidate import, contour premise, or new arithmetic assumption is used.
-/

noncomputable section
open Filter

namespace Zeta23.Step4Compression.Weighted.S2.R3Expected
open Zeta23.OPICATerminal.Weighted

def HeightUniformSupplier : Prop :=
  (∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) ↔
  ∀ β : ℝ, 1 / 2 < β → β < 1 →
    ∃ d : Nat.Primes, AllowedPrime d ∧
      (∀ T : ℝ, 0 ≤ T → TwistsAvoid d β T) ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)

end Zeta23.Step4Compression.Weighted.S2.R3Expected

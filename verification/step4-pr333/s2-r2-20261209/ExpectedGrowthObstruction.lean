import Zeta23.Step4Compression.Weighted.S2.Targets

/-! Literal stronger cofinal-growth expectation, authored before its candidate
proof. The same prime is fixed before both amplitude and horizon. -/

noncomputable section
open DirichletCharacter Filter

namespace Zeta23.Step4Compression.Weighted.S2.R2Expected
open Zeta23.OPICATerminal.Weighted

def ArbitraryAmplitudeViolations : Prop :=
  ∀ (d : Nat.Primes) (β T : ℝ), AllowedPrime d →
    1 / 2 < β → 0 ≤ T → TwistsAvoid d β T →
    ∀ (χ : DirichletCharacter ℂ 18480) {ρ : ℂ},
      entireL χ ρ = 0 → β < ρ.re → |ρ.im| ≤ T →
        ∀ C B : ℝ, ∃ x : ℝ, B ≤ x ∧
          C * x ^ (β - 1) < primeError (d : ℕ) 18480 x

end Zeta23.Step4Compression.Weighted.S2.R2Expected

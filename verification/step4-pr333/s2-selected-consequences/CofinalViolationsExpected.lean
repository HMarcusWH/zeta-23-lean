import Zeta23.Step4Compression.Weighted.S2.Targets

/-! Independent statement frozen before the candidate cofinal-violation proof. -/
namespace Step4S2ViolationsExpected
open Zeta23.OPICATerminal.Weighted Filter DirichletCharacter
noncomputable section

def CofinalViolations : Prop :=
  ∀ (d : Nat.Primes) (β T : ℝ), AllowedPrime d → 1 / 2 < β → 0 ≤ T →
    TwistsAvoid d β T → ∀ (χ : DirichletCharacter ℂ 18480) {ρ : ℂ},
      entireL χ ρ = 0 → β < ρ.re → |ρ.im| ≤ T →
      ∀ B : ℝ, ∃ x : ℝ, B ≤ x ∧
        x ^ (β - 1) < primeError (d : ℕ) 18480 x

end
end Step4S2ViolationsExpected

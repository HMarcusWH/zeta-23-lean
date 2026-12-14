import Zeta23.Step4Compression.Weighted.S2.Targets

/-!
Independent statement fixtures for the selected-prime consequences tranche.
Authored from the mathematical signatures before candidate proof-body creation.
This file imports definitions only; it neither imports nor defines any supplier proof.
It is a new fixture and does not replace the frozen S2.01--S2.04 registry fixtures.
-/

namespace Step4S2ConsequencesExpected
open Zeta23.OPICATerminal.Weighted Filter DirichletCharacter
noncomputable section

def UntwistedResidue : Prop :=
  ∀ {d : Nat.Primes} {b T : ℝ} {ρ : ℂ},
    0 < ρ.re → ∀ χ : DirichletCharacter ℂ 18480,
      entireL χ ρ = 0 → b ≤ ρ.re → |ρ.im| ≤ T →
        TwistsAvoid d b T → weightedResidue d ρ ≠ 0

def ResidueVanishes : Prop :=
  ∀ (d : Nat.Primes) (β T : ℝ), AllowedPrime d → 1 / 2 < β → 0 ≤ T →
    TwistsAvoid d β T →
    (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) →
    ∀ {ρ : ℂ}, β < ρ.re → weightedResidue d ρ = 0

def FiniteHeightNonvanishing : Prop :=
  ∀ (d : Nat.Primes) (β T : ℝ), AllowedPrime d → 1 / 2 < β → 0 ≤ T →
    TwistsAvoid d β T →
    (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) →
    ∀ (χ : DirichletCharacter ℂ 18480) {ρ : ℂ},
      β < ρ.re → |ρ.im| ≤ T → entireL χ ρ ≠ 0

def SupplierNonvanishing : Prop :=
  (∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) →
    ∀ (χ : DirichletCharacter ℂ 18480) {ρ : ℂ},
      1 / 2 < ρ.re → entireL χ ρ ≠ 0

end
end Step4S2ConsequencesExpected

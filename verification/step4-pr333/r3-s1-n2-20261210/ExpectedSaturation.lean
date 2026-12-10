import Zeta23.Step4Compression.Weighted.S1.FiniteHorizonExceptions

/-!
Literal expectations authored during Round 3 research, before candidate source.
Only baseline definitions are imported. These are conditional restrictions on
actual finite-cutoff energy snapshots, not independent arithmetic suppliers.
-/

noncomputable section
open Complex DirichletCharacter Filter
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1

namespace Verification.Step4.R3S1N2Expected

/-- Every fixed finite cutoff has one horizon uniform over its avoided primes.
The horizon may depend on the cutoff, and is chosen after the fixed amplitudes. -/
def FiniteCutoffSaturation : Prop :=
  ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re → 0 ≤ κ →
      κ < 3 * (ρ.re - 1 / 2) →
    ∀ A : Nat.Primes → ℝ, (∀ d, AllowedPrime d → 0 < A d) →
      ∃ H : ℕ → ℝ, (∀ X, max (X : ℝ) 2 ≤ H X) ∧
        ∀ (X : ℕ) (Y : ℝ), H X ≤ Y →
          ∀ d : Nat.Primes, (d : ℕ) ≤ X → AllowedPrime d →
            TwistsAvoid d b |ρ.im| → d ∈ energyBadSnapshot κ A X Y

/-- The prime-count upper bound controls every sufficiently late snapshot at
each fixed cutoff, not just the population satisfying the cofinal Good property. -/
def SnapshotGoodPowerSaving : Prop :=
  ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re → 0 ≤ κ →
      κ < 3 * (ρ.re - 1 / 2) →
    ∀ A : Nat.Primes → ℝ, (∀ d, AllowedPrime d → 0 < A d) →
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ,
        ∀ X ≥ X₀, ∀ᶠ Y : ℝ in atTop,
          (primeCountBelow
            {d : Nat.Primes | AllowedPrime d ∧ weightedEnergy d Y ≤ A d * Y ^ κ}
            X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

end Verification.Step4.R3S1N2Expected

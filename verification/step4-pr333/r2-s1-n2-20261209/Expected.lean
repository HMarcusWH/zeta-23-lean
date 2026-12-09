import Zeta23.Step4Compression.Weighted.S1.FiniteHorizonExceptions

/-!
Independent literal propositions for the R2-06 character-zero obstruction.
Only baseline definitions are imported. No R2 candidate declaration is imported,
aliased, inspected or used to synthesize an expected proposition.
Authored during the mathematical investigation; committed before candidate sources.
This source freeze is not an elaborated-type or compiler acceptance receipt.
-/

noncomputable section
open Filter Set Complex DirichletCharacter
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1

namespace Verification.Step4.R2S1N2Expected

def ResidueNonzero : Prop :=
  ∀ {d : Nat.Primes} (χ : DirichletCharacter ℂ 18480) {b T : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 0 < ρ.re → b ≤ ρ.re → |ρ.im| ≤ T →
    TwistsAvoid d b T → weightedResidue d ρ ≠ 0

def EventualEnergyGrowth : Prop :=
  ∀ {d : Nat.Primes} (hd : AllowedPrime d)
    (χ : DirichletCharacter ℂ 18480) {b h : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    TwistsAvoid d b |ρ.im| → 0 < h → h < 3 * (ρ.re - 1 / 2) →
    ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ weightedEnergy d Y

def NotGood : Prop :=
  ∀ {d : Nat.Primes} (hd : AllowedPrime d)
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    TwistsAvoid d b |ρ.im| → 0 ≤ κ → κ < 3 * (ρ.re - 1 / 2) →
    ¬ Good κ d

def GoodSubsetBad : Prop :=
  ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    0 ≤ κ → κ < 3 * (ρ.re - 1 / 2) →
    {d : Nat.Primes | Good κ d} ⊆ Bad b |ρ.im|

def PowerSavingGood : Prop :=
  ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    0 ≤ κ → κ < 3 * (ρ.re - 1 / 2) →
    PowerSavingCount {d : Nat.Primes | Good κ d}

def NongoodMassInf : Prop := by
  classical
  exact ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    0 ≤ κ → κ < 3 * (ρ.re - 1 / 2) →
    ¬ Summable (fun d : Nat.Primes =>
      if AllowedPrime d ∧ ¬ Good κ d then Real.log (d.1 : ℝ) / d.1 else 0)

def SnapshotMassDiverges : Prop :=
  ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    0 ≤ κ → κ < 3 * (ρ.re - 1 / 2) →
    ∀ (A : Nat.Primes → ℝ), (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (X : ℕ → ℕ) (Y : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto Y atTop atTop →
      Tendsto
        (fun n => ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
          Real.log (d.1 : ℝ) / d.1) atTop atTop

def NoBoundedSnapshots : Prop :=
  ∀ (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ},
    entireL χ ρ = 0 → 1 / 2 < b → b < ρ.re →
    0 ≤ κ → κ < 3 * (ρ.re - 1 / 2) →
    ∀ (A : Nat.Primes → ℝ), (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (X : ℕ → ℕ) (Y : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto Y atTop atTop →
      ¬ ∃ K : ℝ, ∀ n,
        ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
          Real.log (d.1 : ℝ) / d.1 ≤ K

end Verification.Step4.R2S1N2Expected

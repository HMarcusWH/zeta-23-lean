import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions

/-!
Independent expected propositions for the finite-snapshot extraction.
Only the original weighted arithmetic and counting definitions are imported.
The candidate snapshot and persistence modules are deliberately not imported.
Each reference good-prime witness fixes its positive amplitude before all
observation horizons. The finite snapshot uses a fixed positive amplitude for each allowed prime,
chosen before both cutoff sequences, and is written out independently.
These are expected types, not proofs of their propositions.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

universe u

namespace Zeta23.Step4Compression.S1SnapshotExpected

def referenceGood (κ : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ A : ℝ, 0 < A ∧ ∀ B : ℝ, ∃ U : ℝ,
    max B 2 ≤ U ∧ weightedEnergy d U ≤ A * U ^ κ

def referenceMassWeight (G : Set Nat.Primes) (d : Nat.Primes) : ℝ := by
  classical
  exact if d ∈ G then Real.log (d.1 : ℝ) / d.1 else 0

def referenceCountRich (G : Set Nat.Primes) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ B : ℕ,
    ∃ X : ℕ, max B 2 ≤ X ∧ (X : ℝ) ^ (1 - ε) ≤ primeCountBelow G X

def referencePrimeLabels (X : ℕ) : Finset Nat.Primes := by
  classical
  exact (Finset.range (X + 1)).preimage (Subtype.val : Nat.Primes → ℕ)
    (by intro a _ b _ hab; exact Subtype.val_injective hab)

def referenceSnapshot (κ : ℝ) (A : Nat.Primes → ℝ) (X : ℕ) (Y : ℝ) : Finset Nat.Primes := by
  classical
  exact (referencePrimeLabels X).filter
    (fun d => AllowedPrime d ∧ A d * Y ^ κ < weightedEnergy d Y)

def persistentSnapshotWeightExpected : Prop :=
  ∀ {α : Type u}, ∀ w : α → ℝ, (∀ a, 0 ≤ w a) →
    ∀ (A : Set α) (snapshots : ℕ → Finset α) (K : ℝ),
      (∀ n, ∑ a ∈ snapshots n, w a ≤ K) →
      (∀ a ∈ A, ∀ᶠ n : ℕ in atTop, a ∈ snapshots n) →
      Summable (A.indicator w)

def finitePrimeLabelsMembershipExpected : Prop :=
  ∀ (d : Nat.Primes) (X : ℕ),
    d ∈ referencePrimeLabels X ↔ (d : ℕ) ≤ X

def energySnapshotMembershipExpected : Prop :=
  ∀ (d : Nat.Primes) (κ : ℝ) (A : Nat.Primes → ℝ) (X : ℕ) (Y : ℝ),
    d ∈ referenceSnapshot κ A X Y ↔
      (d : ℕ) ≤ X ∧ AllowedPrime d ∧ A d * Y ^ κ < weightedEnergy d Y

def eventuallyEnergyGtOfNotGoodExpected : Prop :=
  ∀ (κ : ℝ) (d : Nat.Primes), AllowedPrime d → ¬ referenceGood κ d →
    ∀ C : ℝ, 0 < C →
      ∀ᶠ Y : ℝ in atTop, C * Y ^ κ < weightedEnergy d Y

def summableNotGoodOfBoundedSnapshotsExpected : Prop :=
  ∀ (κ : ℝ) (A : Nat.Primes → ℝ), (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (X : ℕ → ℕ) (Y : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto Y atTop atTop →
    ∀ K : ℝ,
      (∀ n, ∑ d ∈ referenceSnapshot κ A (X n) (Y n),
        Real.log (d.1 : ℝ) / d.1 ≤ K) →
      Summable (referenceMassWeight {d | AllowedPrime d ∧ ¬ referenceGood κ d})

def massInfGoodOfSummableNotGoodExpected : Prop :=
  ∀ κ : ℝ,
    Summable (referenceMassWeight {d | AllowedPrime d ∧ ¬ referenceGood κ d}) →
      ¬ Summable (referenceMassWeight {d | referenceGood κ d})

def countRichGoodOfBoundedSnapshotsExpected : Prop :=
  ∀ (κ : ℝ) (A : Nat.Primes → ℝ), (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (X : ℕ → ℕ) (Y : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto Y atTop atTop →
    ∀ K : ℝ,
      (∀ n, ∑ d ∈ referenceSnapshot κ A (X n) (Y n),
        Real.log (d.1 : ℝ) / d.1 ≤ K) →
      referenceCountRich {d | referenceGood κ d}

def selectedGoodOfBoundedSnapshotsExpected : Prop :=
  ∀ (κ : ℝ) (A : Nat.Primes → ℝ), (∀ d, AllowedPrime d → 0 < A d) →
    ∀ (X : ℕ → ℕ) (Y : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto Y atTop atTop →
    ∀ K : ℝ,
      (∀ n, ∑ d ∈ referenceSnapshot κ A (X n) (Y n),
        Real.log (d.1 : ℝ) / d.1 ≤ K) →
      ∀ b T : ℝ, 1 / 2 < b → 0 ≤ T →
        ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ referenceGood κ d

end Zeta23.Step4Compression.S1SnapshotExpected

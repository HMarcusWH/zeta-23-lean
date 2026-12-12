import Zeta23.Step4Compression.Weighted.S1.Targets

/-! Independent expected propositions for additive S1 population reductions.
Written from the frozen source definitions, separately from candidate bodies.
This file supplies types only and is not proof acceptance. -/

noncomputable section
open Filter
open scoped Topology
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1

namespace Verification.Step4.S1N2.IndependentExpected

def NullSequenceToAll : Prop :=
  (∃ κ : ℕ → ℝ,
    (∀ i, 0 < κ i) ∧ Tendsto κ atTop (𝓝 0) ∧
      ∀ i, CountRich {d : Nat.Primes | Good (κ i) d}) →
  ∀ κ : ℝ, 0 < κ → CountRich {d : Nat.Primes | Good κ d}

def AllToNullSequence : Prop :=
  (∀ κ : ℝ, 0 < κ → CountRich {d : Nat.Primes | Good κ d}) →
  ∃ κ : ℕ → ℝ,
    (∀ i, 0 < κ i) ∧ Tendsto κ atTop (𝓝 0) ∧
      ∀ i, CountRich {d : Nat.Primes | Good (κ i) d}

def AllNullEquivalence : Prop :=
  (∀ κ : ℝ, 0 < κ → CountRich {d : Nat.Primes | Good κ d}) ↔
  (∃ κ : ℕ → ℝ,
    (∀ i, 0 < κ i) ∧ Tendsto κ atTop (𝓝 0) ∧
      ∀ i, CountRich {d : Nat.Primes | Good (κ i) d})

def AllToSelected : Prop :=
  (∀ κ : ℝ, 0 < κ → CountRich {d : Nat.Primes | Good κ d}) →
  ∀ κ b T : ℝ, 0 < κ → 1 / 2 < b → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d

def NullToSelected : Prop :=
  (∃ κ : ℕ → ℝ,
    (∀ i, 0 < κ i) ∧ Tendsto κ atTop (𝓝 0) ∧
      ∀ i, CountRich {d : Nat.Primes | Good (κ i) d}) →
  ∀ κ b T : ℝ, 0 < κ → 1 / 2 < b → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d

def CountRichNotPowerSaving : Prop :=
  ∀ G : Set Nat.Primes, CountRich G ↔ ¬ PowerSavingCount G

def CountRichDifference : Prop :=
  ∀ G B : Set Nat.Primes,
    CountRich G → PowerSavingCount B → CountRich (G \ B)

def GoodTwistPersistence : Prop :=
  ∀ κ b T : ℝ, CountRich {d : Nat.Primes | Good κ d} →
    1 / 2 < b → 0 ≤ T →
      CountRich {d : Nat.Primes | Good κ d ∧ TwistsAvoid d b T}

end Verification.Step4.S1N2.IndependentExpected

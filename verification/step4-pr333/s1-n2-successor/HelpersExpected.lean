import Zeta23.Step4Compression.Weighted.S1.Targets

/-! Independent expected propositions for the additive S1 helper theorems.
Only the frozen definitions are imported.  Binder order and implicitness
are retained; no candidate theorem or expected RHS is imported. -/

noncomputable section
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1

namespace Verification.Step4.S1N2.IndependentHelperExpected

def CountRichMonotone : Prop :=
  ∀ {G H : Set Nat.Primes}, G ⊆ H → CountRich G → CountRich H

def GoodMonotone : Prop :=
  ∀ {κ κ' : ℝ} {d : Nat.Primes},
    Good κ d → κ ≤ κ' → Good κ' d

def GeneralGoodMonotone : Prop :=
  ∀ {p L κ κ' : ℝ} {d : Nat.Primes},
    GeneralGood p L κ d → κ ≤ κ' → GeneralGood p L κ' d

def CountRichGoodMonotone : Prop :=
  ∀ {κ κ' : ℝ}, κ ≤ κ' →
    CountRich {d : Nat.Primes | Good κ d} →
      CountRich {d : Nat.Primes | Good κ' d}

def GoodPrimeTwistSelection : Prop :=
  ∀ κ b T : ℝ, CountRich {d : Nat.Primes | Good κ d} →
    1 / 2 < b → 0 ≤ T →
      ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d

def SelectedAbove : Prop :=
  ∀ κ₀ : ℝ,
    (∀ κ : ℝ, κ₀ ≤ κ → CountRich {d : Nat.Primes | Good κ d}) →
      ∀ κ b T : ℝ, κ₀ ≤ κ → 1 / 2 < b → 0 ≤ T →
        ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d

def PowerSavingFromNotCountRich : Prop :=
  ∀ G : Set Nat.Primes, (¬ CountRich G) → PowerSavingCount G

def PrimeCountUnion : Prop :=
  ∀ G H : Set Nat.Primes, ∀ X : ℕ,
    primeCountBelow (G ∪ H) X ≤ primeCountBelow G X + primeCountBelow H X

def PowerSavingUnion : Prop :=
  ∀ {G H : Set Nat.Primes},
    PowerSavingCount G → PowerSavingCount H → PowerSavingCount (G ∪ H)

end Verification.Step4.S1N2.IndependentHelperExpected

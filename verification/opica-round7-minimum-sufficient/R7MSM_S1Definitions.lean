import Zeta23.OPICATerminal.Analytic.Weighted.WeightedGrowth
import Zeta23.ExceptionalZero.NontrivialZeroConversion

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Set Filter
namespace OPICAMSM

def Good (κ : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ κ

noncomputable def MassWeight (G : Set Nat.Primes) (d : Nat.Primes) : ℝ := by
  classical
  exact if d ∈ G then Real.log (d.1 : ℝ) / (d.1 : ℝ) else 0

def MassInf (G : Set Nat.Primes) : Prop := ¬ Summable (MassWeight G)

def Bad (b T : ℝ) : Set Nat.Primes :=
  {d | AllowedPrime d ∧ ¬ TwistsAvoid d b T}

def S1Supplier : Prop :=
  ∀ κ : ℝ, 0 < κ → MassInf {d | Good κ d}

end OPICAMSM

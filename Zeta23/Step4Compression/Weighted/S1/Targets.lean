import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
import Zeta23.Step4Compression.Common.Definitions

/-! Open target definitions, not theorems. Good and Bad are copied at the
mathematical interface of the frozen R7MSM definitions; exact bridge is a
separate checked join. -/
namespace Zeta23.Step4Compression.Weighted.S1
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Filter
open scoped Topology
noncomputable section

def Good (κ : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
    max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ κ

def Bad (b T : ℝ) : Set Nat.Primes :=
  {d | AllowedPrime d ∧ ¬ TwistsAvoid d b T}

def GeneralGood (p L κ : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
    max B 2 ≤ Y ∧ generalWeightedEnergy d p L Y ≤ C * Y ^ κ

def countRich_good_supplier_target : Prop :=
  ∀ κ : ℝ, 0 < κ → CountRich {d | Good κ d}

def countRich_good_supplier_null_sequence_target : Prop :=
  ∃ κ : ℕ → ℝ, (∀ i, 0 < κ i) ∧ Tendsto κ atTop (𝓝 0) ∧
    ∀ i, CountRich {d | Good (κ i) d}

def selected_prime_cofinal_supplier_target : Prop :=
  ∀ κ b T : ℝ, 0 < κ → 1 / 2 < b → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d

end
end Zeta23.Step4Compression.Weighted.S1

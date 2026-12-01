import Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
import Zeta23.RHReference.NativeDirect.GeneralizedRateTransfer

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.OPICARound6.PrimeDeficit
namespace OPICAUnifiedR7.ResearchTargets

def fixed_twist_cofinal_windows : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ (p L C κ U t : ℝ), 1 ≤ p → 1 < L → 0 ≤ C → 0 ≤ κ →
        1 ≤ U → ε + κ / (p * L) < t →
        (∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
          generalWeightedEnergy d p L Y ≤ C * Y ^ κ) →
        ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
          ∀ x ∈ Icc Y (Y ^ U), |literalG x| ≤ x ^ (1 / 2 + t)

end OPICAUnifiedR7.ResearchTargets

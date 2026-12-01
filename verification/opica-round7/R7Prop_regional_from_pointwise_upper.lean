import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedArithmeticUpper
import Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
namespace OPICAUnifiedR7.ResearchTargets

def regional_from_pointwise_upper : Prop :=
  ∀ (d : Nat.Primes) (b T p L t : ℝ),
    AllowedPrime d → 1 / 2 < b → 0 ≤ T → TwistsAvoid d b T →
    1 ≤ p → 1 < L → 0 < t →
    (∀ᶠ x : ℝ in atTop, weightedRamp d x ≤ x ^ (1 / 2 + t)) →
    ∀ ρ ∈ zetaZeroConfig.carrier, |ρ.im| ≤ T →
      |ρ.re - 1 / 2| ≤ max (b - 1 / 2) t

end OPICAUnifiedR7.ResearchTargets

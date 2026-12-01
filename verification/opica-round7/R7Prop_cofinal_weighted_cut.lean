import Zeta23.OPICATerminal.Analytic.Weighted.WeightedArithmeticUpper

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
namespace OPICAUnifiedR7.ResearchTargets

def cofinal_weighted_cut : Prop :=
  ∀ (d : Nat.Primes), AllowedPrime d → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ ε

end OPICAUnifiedR7.ResearchTargets

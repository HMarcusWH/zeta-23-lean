import R7MSM_S1Definitions

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted Set Filter OPICAMSM
open scoped BigOperators
namespace OPICAMSM.ResearchTargets

def population_selection : Prop :=
  ∀ (G : Set Nat.Primes), (∀ d ∈ G, AllowedPrime d) → MassInf G → ∀ b T : ℝ, 1/2 < b → 0 ≤ T → ∃ d ∈ G, TwistsAvoid d b T

end OPICAMSM.ResearchTargets

import R7MSM_S1Definitions

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted Set Filter OPICAMSM
open scoped BigOperators
namespace OPICAMSM.ResearchTargets

def bad_weight_summable : Prop :=
  ∀ b T : ℝ, 1/2 < b → 0 ≤ T → Summable (MassWeight (Bad b T))

end OPICAMSM.ResearchTargets

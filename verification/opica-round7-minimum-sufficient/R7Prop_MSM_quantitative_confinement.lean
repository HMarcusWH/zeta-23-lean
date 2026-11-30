import R7MSM_S1Definitions

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted Set Filter OPICAMSM
open scoped BigOperators
namespace OPICAMSM.ResearchTargets

def quantitative_confinement : Prop :=
  ∀ κ : ℝ, 0 < κ → MassInf {d | Good κ d} → displacement ≤ κ / 3

end OPICAMSM.ResearchTargets

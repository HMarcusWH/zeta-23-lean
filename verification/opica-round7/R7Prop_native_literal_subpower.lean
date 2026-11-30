import Zeta23.RHReference.NativeDirect.WindowSupply

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.OPICARound6.PrimeDeficit
namespace OPICAUnifiedR7.ResearchTargets

def native_literal_subpower : Prop :=
  ∀ η : ℝ, 0 < η → ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ literalGEnergy Y ≤ Y ^ η

end OPICAUnifiedR7.ResearchTargets

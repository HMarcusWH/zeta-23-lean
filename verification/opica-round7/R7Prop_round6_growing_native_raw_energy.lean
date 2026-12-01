import Zeta23.OPICARound6.PrimeFactorPaths.NativeFullTransfer

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
open Zeta23.OPICARound6.PrimeFactorPaths Zeta23.OPICARound6.PrimeFactorPaths.NativeCells
namespace OPICAUnifiedR7.ResearchTargets

def round6_growing_native_raw_energy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, ∃ X : ℕ,
    max B 2 ≤ X ∧
      (∑ j ∈ wholeCoarseKeys X,
        weight j * (max (RoughNodeCharges.charge (roughCutoff X) (rawLabels X j)) 0)^2)
        ≤ C * (X : ℝ)^ε

end OPICAUnifiedR7.ResearchTargets

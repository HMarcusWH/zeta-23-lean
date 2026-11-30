import R7MSM_GenericDefinitions

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted Set Filter BigOperators OPICAMSM
namespace OPICAMSM.ResearchTargets

def mean_slope_spread : Prop :=
  ∀ (ι : Type) (s : Finset ι) (w q H : ι → ℝ), (∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ q i ∧ 0 < H i) → (∑ i ∈ s, w i) = 1 → (∑ i ∈ s, w i * phi (q i) (H i)) ≤ phi (∑ i ∈ s, w i * q i) (∑ i ∈ s, w i * H i)

end OPICAMSM.ResearchTargets

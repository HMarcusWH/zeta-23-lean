import R7MSM_GenericDefinitions

noncomputable section
open Set Filter OPICAMSM
open scoped BigOperators
namespace OPICAMSM.ResearchTargets

def sharp_rank_three_trace : Prop :=
  ∀ a u v w : ℝ, 1 ≤ a → a⁻¹ ≤ u → u ≤ a → a⁻¹ ≤ v → v ≤ a → a⁻¹ ≤ w → w ≤ a → u*v*w=1 → u+v+w ≤ a+1+a⁻¹

end OPICAMSM.ResearchTargets

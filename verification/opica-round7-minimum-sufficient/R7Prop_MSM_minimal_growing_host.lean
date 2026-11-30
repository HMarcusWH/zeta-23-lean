import R7MSM_GenericDefinitions

noncomputable section
open Set Filter OPICAMSM
open scoped BigOperators
namespace OPICAMSM.ResearchTargets

def minimal_growing_host : Prop :=
  ∀ x ε m k n : ℝ, 0 < x → 0 ≤ n → x^(1/2-ε) ≤ m → x*m ≤ k → k ≤ n^2*x^(1/2-ε) → Real.sqrt x ≤ n

end OPICAMSM.ResearchTargets

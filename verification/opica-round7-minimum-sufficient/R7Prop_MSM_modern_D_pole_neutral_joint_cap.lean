import Zeta23.OPICARound4.NativeJointIndex

namespace OPICAMSM.ResearchTargets

/-- Exact D3 leaf of the retained native joint-index closure register.
The threshold precedes all sufficiently late apertures and all cutoffs.
This definition is a research target; it supplies no proof or theorem authority. -/
def modern_D_pole_neutral_joint_cap : Prop :=
  ∃ R : ℝ, ∀ L : ℝ, R < L → ∀ K : ℕ, 3 ≤ K →
    Zeta23.OPICARound4.NativeJointNegativeIndexAtMostOne L K

end OPICAMSM.ResearchTargets

import Zeta23.CCM.BoundaryFlatApproximation
import Zeta23.CCM.LocalizedWeilRestriction
import Zeta23.CCM.SourceNormalizationRepair

noncomputable section
namespace OPICAMSM.ResearchTargets
open Zeta23.CCM Complex Function MeasureTheory Real Set

/-- Fixed-aperture source-correct form-core target. This does not identify an
external ambient Weil operator or assert spectral convergence. -/
def r004_canonical_form_core : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ h : ℝ → ℂ, ContDiff ℝ 2 h →
    tsupport h ⊆ Ioo 0 L → ∀ η : ℝ, 0 < η →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ u : Fin (2 * N + 1) → ℂ,
      BoundaryFlatCoefficients N u ∧
      (∫ x, ‖(localizedFiniteVector L N u - h) x‖) < η ∧
      (∫ x, ‖deriv (deriv (localizedFiniteVector L N u - h)) x‖) < η ∧
      localizedWeilAdditiveRHS (localizedFiniteVector L N u)
        (localizedFiniteVector L N u) =
          quadraticForm (canonicalSourceMatrix L N) u

end OPICAMSM.ResearchTargets

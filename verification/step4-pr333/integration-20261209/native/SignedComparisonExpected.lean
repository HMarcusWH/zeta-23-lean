import Zeta23.OPICAFollowup.NativeWindowRate

/- Conditional comparisons reconstructed after the original research.
   The bound and the cofinal sign condition are both independent inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open Zeta23 Zeta23.OPICAFollowup

namespace SignedComparisonExpected

def displacement_eq_zero_of_cofinal_nonpositive : Prop :=
  ∀ {C : ℝ}, 1 < C → ∀ E : ℝ → NNReal,
    Tendsto (fun T : ℝ => Real.log (1 + (E T : ℝ)) / (2*T)) atTop (𝓝 0) →
    (∀ R : ℝ, ∃ T : ℝ, R ≤ T ∧
      (∫ t : ℝ in Icc (T - C * Real.log T) T, |primeFieldFamily 0 t| ^ 2) - (E T : ℝ) ≤ 0) →
    nativeZeroDisplacementSup = 0

def no_right_zero_of_cofinal_nonpositive : Prop :=
  ∀ {C : ℝ}, 1 < C → ∀ E : ℝ → NNReal,
    Tendsto (fun T : ℝ => Real.log (1 + (E T : ℝ)) / (2*T)) atTop (𝓝 0) →
    (∀ R : ℝ, ∃ T : ℝ, R ≤ T ∧
      (∫ t : ℝ in Icc (T - C * Real.log T) T, |primeFieldFamily 0 t| ^ 2) - (E T : ℝ) ≤ 0) →
    ∀ ρ : zetaZeroConfig.carrier, (ρ : ℂ).re ≤ 1/2

end SignedComparisonExpected

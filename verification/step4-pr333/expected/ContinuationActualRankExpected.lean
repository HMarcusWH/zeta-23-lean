import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

noncomputable section
open Real Finset Module LinearMap Submodule Parameters
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Step4PR333Expected.ContinuationActualRank

/-- The receiving premise concerns the exact source's chosen translates,
not an independently chosen matrix family or a spectral lift. -/
def ExactEnoughOfPaidGain : Prop :=
  ∀ (P : Parameters) (D : Data P),
    0<finrank ℂ D.Column → 0<D.rowDim → 1000≤D.b →
    (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim →
    (∀ t : Finset D.G,
      (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range):ℝ)<(1-103/D.b^4)*D.rowDim →
      ∃ i∉t, (19/20:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim)*
        ((1-103/D.b^4)*D.rowDim-finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range))≤
        (finrank ℂ ↥(⨆ s ∈ insert i t, (D.projectedPoincare s).range):ℝ)-
          finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)) → ExactEnough D

end Step4PR333Expected.ContinuationActualRank

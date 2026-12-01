import Zeta23Arithmetic.New.Endgame.LongForms
import Zeta23Arithmetic.New.Filling.FillingTheorem

/-! Actual old enough-forms statement and row positivity, without using the
old proofs. Both propositions are independent supplier targets. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Finset LinearMap Real Submodule Module
noncomputable section

def data_rowdim_pos_independent_target : Prop :=
  ∀ {P} (D : Data P), 0 < D.rowDim

def enough_forms_via_projected_coverage_direct_target : Prop :=
  ∀ {P} (D : Data P), 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
    ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.rowDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

end
end Zeta23Arithmetic.Research.Step4Compression.S3

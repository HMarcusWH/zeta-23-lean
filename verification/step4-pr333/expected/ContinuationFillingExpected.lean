import Zeta23Arithmetic.New.Filling.FillingTheorem

noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module Filling Submodule Parameters
namespace Step4PR333Expected.ContinuationFilling

-- The two actual arithmetic endpoints are independently stated directly on Data.
def RowPos : Prop := ∀ {P : Parameters} (D : Data P), 0<D.rowDim

def KernelLoss : Prop := ∀ {P : Parameters} (D : Data P),
  (finrank ℂ (LinearMap.ker (D.ramifyingOp .univ)):ℝ) ≤
    D.f * (D.N-1:ℝ)⁻¹ * finrank ℂ D.Column

end Step4PR333Expected.ContinuationFilling

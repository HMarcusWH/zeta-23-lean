import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

noncomputable section
open Real Finset Module Parameters
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q
open Zeta23Arithmetic.Research.Step4Compression.S34

def data_integral_quotient_completion_target : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
      0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      V≤n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
      FullQuotientCompletion D n k y V δ Q g

def quotient_budget_admissible_scales_target : Prop := FullQuotientSupplier

end Zeta23Arithmetic.Research.Step4Compression.S4Q

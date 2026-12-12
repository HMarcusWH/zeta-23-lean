import Zeta23Arithmetic.New.Endgame.LongForms
import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

/-! Exact old quantified short/long interfaces, deliberately not theorems.
No near-spanning premise is silently added or deleted. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Finset LinearMap Real Submodule Module Parameters LevelPlaces.LevelForm
noncomputable section

def short_family_covolume_independent_target : Prop :=
  ∀ {P} (D : Data P), ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
    (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧
    ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget))

def long_forms_independent_target : Prop :=
  ∀ {P} (D : Data P) {n : ℕ} (y : Fin n → D.rows) (δ V : ℝ),
    LinearIndependent ℂ y → (1 - 4 / D.b ^ 2) * D.rowDim ≤ n →
    D.IndexLe y δ → (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ V + 2 * δ

def data_rowdim_pos_for_exact_covolume_target : Prop :=
  ∀ {P} (D : Data P), 0 < D.rowDim

/-- Selected-family lower comparison, distinct from ExactLong. -/
def long_forms_independent_selected_quotient_target : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
      0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      Zeta23Arithmetic.Research.Step4Compression.S34.FullQuotientCompletion D n k y V δ Q g ∧
      D.rowDim*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g

def joint_aggregate_supply_target : Prop :=
  Zeta23Arithmetic.Research.Step4Compression.S34.FullAggregateSupplier

end
end Zeta23Arithmetic.Research.Step4Compression.S34Plus

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-!
Literal R3-03 follow-up receiver expectations frozen before the new global
endpoint-supply proof bodies. These preserve the original actual carrier,
strict cap, index predicate, exact short type and all ordinary embeddings.
No depth-distribution, marked endpoint, index supplier or positivity premise
is added. The new source will retain explicit B051/B052 arithmetic inputs.
-/

noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R3S34PlusFollowupExpected

def selected_endpoint_target_expected : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ (w : M48SelectedPrefix D) (δ : ℝ),
      w.n = Nat.ceil ((1-4/D.b^2)*D.rowDim) ∧
      δ = (w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
          (D.allowedLoss D.N * log D.N) +
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
          (129 / D.logB) * D.loss p * finrank ℂ D.Column *
            (w.t.card : ℝ) * log (p : ℝ) ∧
      δ ≤ 5*D.rowDim*log (1+D.b^2)*D.budget ∧
      D.IndexLe w.y δ ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))

def selected_endpoint_supply_expected : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (w : M48SelectedPrefix D) (δ : ℝ),
      δ ≤ 5*D.rowDim*log (1+D.b^2)*D.budget ∧ D.IndexLe w.y δ

def selected_endpoint_exact_short_expected : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
      (1-4/D.b^2)*D.rowDim ≤ n ∧
      (∃ δ ≤ 5*D.rowDim*log (1+D.b^2)*D.budget, D.IndexLe y δ) ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
        exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

end R3S34PlusFollowupExpected

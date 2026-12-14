import Zeta23Arithmetic.New.Rows.ComparisonForms

/-! Literal expected type of the positive-row comparison construction.
This fixture imports the retained definitions, independently of the repaired
theorem. The positive-row premise remains explicit. -/

noncomputable section
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair

namespace Step4PR333Expected

def ComparisonFormsOfRowPos : Prop :=
  ∀ {P : Parameters} {D : Data P} (j : D.LiftIndex) (hrow : 0 < D.rowDim),
    ∃ (γ : D.Twist → ℂ) (A : Tables j →ₗ[ℂ] D.goodForms (D.spaceW j))
      (gl : ∀ ϑ : D.Twist, Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV), (∀ ϑ, γ ϑ ≠ 0 ∧ ‖γ ϑ / γ 1‖ ^ 2 = Data.heckeValueProd j ϑ / Data.heckeValueProd j 1) ∧
  (∀ ϑ : D.Twist,
    (LinearMap.adjoint (𝕜 := ℂ) (E := D.goodForms (D.spaceW j)) (F := (D.auxPair ϑ j).FormV)
      (D.goodLift ϑ j) ∘ₗ gl ϑ : Tables j →ₗ[ℂ] D.goodForms (D.spaceW j)) = γ ϑ • A) ∧
  Function.Surjective A ∧ (∀ (ϑ :
  D.Twist) y, AuxPair.IsTested _ D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ ((LinearMap.adjoint (𝕜 := ℂ) (F := D.goodForms (D.spaceW j)) A) y))) ∧
  (∀ ϑ ζ l [Fact l.Prime] (φ : PadicPlace l), l.Coprime ϑ.levelNorm → (∀ a, weylGauge (ι :=
  ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) → gl ϑ ζ ∈ LevelForm.integralForms φ) ∧ ∀ ζ σ,
  smallHookNumber j * (gl 1 ζ).normSqAt σ ≤ exp (2 * (D.r * D.B₀)) * ∑ a, weylNormSq (σ ∘ ζ a)

end Step4PR333Expected

end

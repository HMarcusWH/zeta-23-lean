import Mathlib.NumberTheory.LSeries.RiemannZeta
import Zeta23Arithmetic.New.Endgame.LongForms

/-! Statement-only comparison for the direct S3 route. The family statement
uses the quantifiers and bounds of the original covolume theorem. -/
namespace Step4PR333Expected.S3DirectCompletion
open Finset LinearMap Real Submodule Module Parameters LevelPlaces.LevelForm
noncomputable section

def Enough : Prop :=
  ∀ {P : Parameters} (D : Data P), 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
    ∃ t : Finset D.G,
      #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.rowDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

def Family : Prop :=
  ∀ {P : Parameters} (D : Data P), ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
    (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧
    ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget))

def Terminal : Prop := RiemannHypothesis

end
end Step4PR333Expected.S3DirectCompletion

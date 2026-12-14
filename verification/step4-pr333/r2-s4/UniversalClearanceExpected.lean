import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic

/-! Independent literal expectations for the R2-04 determinant-price obstruction.
Authored before the candidate proof. These are supplemental research statements,
not replacements for any frozen S4 or M48 contract. No candidate module is imported.
-/

noncomputable section
open scoped BigOperators

namespace R2S4UniversalClearanceExpected

def ColumnFactorsDvdDet.{uO, uI} : Prop :=
  ∀ {O : Type uO} {I : Type uI} [CommRing O] [Fintype I] [DecidableEq I]
    (b : I → O) (A : Matrix I I O),
    (∀ i j, b j ∣ A i j) → (∏ j, b j) ∣ A.det

def ColumnDepthBudgetIff.{uO, uI, uF} : Prop :=
  ∀ {O : Type uO} {I : Type uI} {F : Type uF}
    [CommRing O] [Fintype I] [DecidableEq I] [NormedField F]
    (sigma : O →+* F) (pi : O) (ell : ℝ),
    (∀ a : O, ‖sigma a‖ ≤ 1) →
    ‖sigma pi‖ = Real.exp (-ell) →
    ∀ (depth : I → ℕ) (B : ℝ),
      (∃ A : Matrix I I O,
        (∀ i j, pi ^ depth j ∣ A i j) ∧
        Real.exp (-B) ≤ ‖sigma A.det‖) ↔
      ((∑ j, depth j : ℕ) : ℝ) * ell ≤ B

def DepthSumEqLayerCounts.{uI} : Prop :=
  ∀ {I : Type uI} [Fintype I] [DecidableEq I]
    (depth : I → ℕ) (H : ℕ),
    (∀ j, depth j ≤ H) →
    (∑ j, depth j) =
      ∑ k ∈ Finset.range H, (Finset.univ.filter (fun j => k < depth j)).card

end R2S4UniversalClearanceExpected

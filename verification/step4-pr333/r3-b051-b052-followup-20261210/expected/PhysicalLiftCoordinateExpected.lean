import Mathlib.LinearAlgebra.Quotient.Basic
import Zeta23Arithmetic.New.Core.ModuleIndex
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CoordinateDefs

/-!
Independent literal expectations for the R3-02 follow-up physical lift.
No follow-up candidate is imported. These are propositions to be compared,
not proofs or qualification receipts. The actual theta map, finite sum of
scaled projected Poincare maps, orthonormal coordinates, and local integral
target are expanded. The R3-01 quantitative rank statement and positivity
are explicit proposed-input hypotheses in the third expectation.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators Classical Pointwise

namespace R3B051B052FollowupExpected

def actualLiftFamily : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ) {n : ℕ} (s : Fin n → D.G),
    let F : (Fin n → D.ramifiedColumns) →ₗ[ℂ] D.rows :=
      ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).comp (LinearMap.proj i))
    (∀ ϑ : D.MFoldTwist, Function.Injective (D.Θ ϑ)) ∧
      Function.Injective D.m47LiftMap ∧
      D.m47LiftedRows.subtype.comp (D.m47LiftMap.comp F) = (D.Θ 1).comp F ∧
      (D.m47LiftMap.comp F).ker = F.ker ∧
      (∀ ϑ : D.MFoldTwist,
        ((D.Θ ϑ).comp F).ker = F.ker ∧
        finrank ℂ ((D.Θ ϑ).comp F).range = finrank ℂ F.range)

def actualCoordinateTarget : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (ϑ : D.MFoldTwist)
    (b : OrthonormalBasis (Fin D.rowDim) ℂ D.m47LiftedRows)
    (q : ℚ) {n : ℕ} (s : Fin n → D.G),
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    let F : (Fin n → D.ramifiedColumns) →ₗ[ℂ] D.rows :=
      ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).comp (LinearMap.proj i))
    let e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ) :=
      D.m47LiftEquiv.trans (m43Coord b)
    let C : (Fin n → D.ramifiedColumns) →ₗ[ℂ] (Fin D.rowDim → ℂ) :=
      e.toLinearMap.comp F
    let N : Submodule embValRing D.rows :=
      (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    let Nc : Submodule embValRing (Fin D.rowDim → ℂ) :=
      (integralForms ι).comap
        (((D.Θ ϑ).comp e.symm.toLinearMap).restrictScalars embValRing)
    Nc = N.map (e.toLinearMap.restrictScalars embValRing) ∧
      Nc.comap (C.restrictScalars embValRing) =
        N.comap (F.restrictScalars embValRing) ∧
      (∃ E : (D.rows ⧸ N) ≃ₗ[embValRing] ((Fin D.rowDim → ℂ) ⧸ Nc),
        ∀ x : D.rows, E (N.mkQ x) = Nc.mkQ (e x)) ∧
      (∀ (A : Submodule embValRing (Fin n → D.ramifiedColumns)) (z : embValRing),
        IndexDvd (A.map (F.restrictScalars embValRing)) N z ↔
          IndexDvd (A.map (C.restrictScalars embValRing)) Nc z) ∧
      (∀ (m : ℕ) (x : Fin m → (Fin n → D.ramifiedColumns))
        (U : Matrix (Fin m) (Fin m) embValRing),
        (∀ i, D.Θ ϑ (∑ k, U i k • F (x k)) ∈ integralForms ι) ↔
          ∀ i, ∑ k, U i k • C (x k) ∈ Nc)

def actualCoordinateRank : Prop :=
  ∀ {P : Parameters} (D : Data P)
    (b : OrthonormalBasis (Fin D.rowDim) ℂ D.m47LiftedRows)
    (a : Basis (Fin (finrank ℂ D.ramifiedColumns)) ℂ D.ramifiedColumns)
    (q : ℚ) (hq : q ≠ 0) (s : D.G)
    (hRank : (1 - 5001 / (1000 * D.b ^ 4)) * (finrank ℂ D.Column : ℝ) ≤
      (finrank ℂ (D.projectedPoincare s).range : ℝ))
    (hPos : 0 < finrank ℂ (D.projectedPoincare s).range),
    let C : D.ramifiedColumns →ₗ[ℂ] (Fin D.rowDim → ℂ) :=
      (D.m47LiftEquiv.trans (m43Coord b)).toLinearMap.comp
        ((q : ℂ) • D.projectedPoincare s)
    finrank ℂ C.range = finrank ℂ (D.projectedPoincare s).range ∧
      (1 - 5001 / (1000 * D.b ^ 4)) * (finrank ℂ D.Column : ℝ) ≤
        (finrank ℂ C.range : ℝ) ∧
      ∃ (j : Fin (finrank ℂ D.ramifiedColumns)) (i : Fin D.rowDim), C (a j) i ≠ 0

end R3B051B052FollowupExpected

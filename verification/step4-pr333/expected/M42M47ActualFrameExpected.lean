import Zeta23Arithmetic.New.Filling.FillingTheorem
import Zeta23Arithmetic.New.Endgame.ShortAndEnough
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets

/-! Statement-only fixtures for the archived unramified Filling trace,
actual row-rank lower bound, and the two exact row-positivity interfaces. -/
noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module LinearMap Submodule Filling
open scoped BigOperators

namespace Step4PR333Expected.M42M47ActualFrame
universe u

def UnramifiedFillingTrace : Prop :=
  ∀ {E : Type} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] {g c} [Module.Finite ℂ V] {ρ : Representation ℂ S.GRes V},
    (∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V},
    (∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
      ofReal c * S.amplitudeSum .univ x.1 s y.1 (x.2, y.2)) →
    (∀ i, IsCentralProj (g i)) →
    (∀ i, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) →
    0 < c →
    finrank ℂ (ρ.asAlgebraHom (piTensorElem g)).range ≤
      Nat.card S.GRes * S.besselDegree * mass E 𝔰.r →
    0 < (S.columnDim : ℝ) →
    let R := ρ.asAlgebraHom (piTensorElem g)
    let d := (finrank ℂ R.range : ℝ)
    let e := (S.b ^ 4)⁻¹
    0 < finrank ℂ R.range ∧
    ∀ (n : ℕ) (z : Fin n → R.range), Orthonormal ℂ z →
      (S.columnDim / d) * ((n : ℝ) - Real.sqrt (19 * e * d * n) - e * d) ≤
      (∑ s : S.GRes, ∑ j,
        ‖(R.rangeRestrict ∘ₗ ρ s ∘ₗ Q).range.starProjection (z j)‖ ^ 2) /
        (Fintype.card S.GRes : ℝ)

def FillingGoodRangeRank : Prop :=
  ∀ {E : Type} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] {g c} [Module.Finite ℂ V] {ρ : Representation ℂ S.GRes V},
    (∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V},
    (∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
      ofReal c * S.amplitudeSum .univ x.1 s y.1 (x.2, y.2)) →
    (∀ i, IsCentralProj (g i)) →
    (∀ i, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) →
    0 < c →
    (1 - 5 * (S.b ^ 4)⁻¹) * (S.columnDim : ℝ) ≤
      (finrank ℂ (ρ.asAlgebraHom (piTensorElem g)).range : ℝ)

def ActualRowRank : Prop :=
  ∀ {P} (D : Data P), (1 - 5 * (D.b ^ 4)⁻¹) * (finrank ℂ D.Column : ℝ) ≤ D.rowDim

def ActualRowPositive : Prop := ∀ {P} (D : Data P), 0 < D.rowDim

def S3RowPositive : Prop :=
  Zeta23Arithmetic.Research.Step4Compression.S3.data_rowdim_pos_independent_target

def S34PlusRowPositive : Prop :=
  Zeta23Arithmetic.Research.Step4Compression.S34Plus.data_rowdim_pos_for_exact_covolume_target

end Step4PR333Expected.M42M47ActualFrame

import Zeta23Arithmetic.New.Filling.FillingTheorem

/-! Independent statement source for the M21 pre-spread fragments.
The original Filling moment data are the authority, not a theorem body
from the continuation module. This file has not been elaborated. -/
noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module Filling Submodule Parameters
namespace Step4PR333Expected.ContinuationPreSpread
universe u v

def NormalizedGram : Prop :=
  ∀ {E : Type u} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] {c : ℝ} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V},
    (∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ) →
    ∀ {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V},
    (∀ s x y, ⟪ρ s (Q (.single y 1)),Q (.single x 1)⟫_ℂ =
      ofReal c*S.amplitudeSum .univ x.1 s y.1 (x.2,y.2)) →
    0<c → ∃ t : ℝ,t≠0 ∧
      let P := t • Q
      (∀ a b x y, ⟪ρ b (P (.single y 1)),ρ a (P (.single x 1))⟫_ℂ =
        S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume) ∧
      (∑ x, ‖(P.adjoint ∘ₗ P-1) (.single x 1)‖ ≤ (S.b^4)⁻¹*S.columnDim)

def NormalizedEnergy : Prop :=
  ∀ {E : Type u} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] [Module.Finite ℂ V] {ρ : Representation ℂ S.GRes V}
    (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V),
    (∀ a b x y, ⟪ρ b (P (.single y 1)),ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume) →
    ∑ s : S.GRes, energy (S.amplitudeSum .univ) {s} ≤ (1+9/S.b^4)*S.mainEnergy

def BadMass : Prop :=
  ∀ {E : Type u} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] {g} [Module.Finite ℂ V] {ρ : Representation ℂ S.GRes V},
    (∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ) →
    ∀ (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V),
    (∀ a b x y, ⟪ρ b (P (.single y 1)),ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume) →
    (∀ i, IsCentralProj (g i)) →
    (∀ i, ((1-g i).coeff 1).re≤(S.b^8)⁻¹/2) →
    ∑ x : S.Classes × S.BesselCoord,
      ‖ρ.asAlgebraHom (1-piTensorElem g) (P (.single x 1))‖^2≤4*(S.b^4)⁻¹*S.columnDim

def PositiveRange : Prop :=
  ∀ {E : Type u} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] {g} {c : ℝ} [Module.Finite ℂ V] {ρ : Representation ℂ S.GRes V},
    (∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ) →
    ∀ {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V},
    (∀ s x y, ⟪ρ s (Q (.single y 1)),Q (.single x 1)⟫_ℂ =
      ofReal c*S.amplitudeSum .univ x.1 s y.1 (x.2,y.2)) →
    (∀ i, IsCentralProj (g i)) →
    (∀ i, ((1-g i).coeff 1).re≤(S.b^8)⁻¹/2) →
    0<c → 0<(S.columnDim:ℝ) → 0<finrank ℂ (ρ.asAlgebraHom (piTensorElem g)).range

end Step4PR333Expected.ContinuationPreSpread

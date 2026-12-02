import Zeta23Arithmetic.New.Filling.FillingTheorem

/-! Provisional statement-only challenge. Transcribed from the M24 candidate declaration
headers, without importing those proof bodies. Not an independently reviewed type,
not an elaborated digest, and not proof authority. -/
noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix MeasureTheory IntegralPlace Real Matrix.Module LinearMap Submodule Filling
open scoped BigOperators
namespace Step4PR333Expected.ContinuationM24Filling
universe u v

def CenteredComap : Prop :=
  ∀ {E : Type u} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [WeilData E] {g c} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ)
    {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)),Q (.single x 1)⟫_ℂ=
      ofReal c*S.amplitudeSum .univ x.1 s y.1 (x.2,y.2))
    (hg : ∀ i, IsCentralProj (g i))
    (hb : ∀ i, ((1-g i).coeff 1).re≤(S.b^8)⁻¹/2)
    (hc : 0<c)
    (hD : finrank ℂ (ρ.asAlgebraHom (piTensorElem g)).range≤
      Nat.card S.GRes*S.besselDegree*mass E 𝔰.r)
    (hcols : 0<(S.columnDim:ℝ)),
    let R := ρ.asAlgebraHom (piTensorElem g)
    let d := (finrank ℂ R.range:ℝ)
    let e := (S.b^4)⁻¹
    0<d ∧ (1-5*e)*S.columnDim≤d ∧
    ∀ F : Submodule ℂ R.range, ∃ s : S.GRes,
      (S.columnDim/d)*(d-finrank ℂ F-Real.sqrt (19*e*d*(d-finrank ℂ F))-2*e*d)≤
        (S.columnDim:ℝ)-finrank ℂ (F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q))

end Step4PR333Expected.ContinuationM24Filling

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M21PreSpreadCandidates

/-! M47: actual F1/F2 source join, without F3, row mass upper, old spread,
old row-positive, or a theta-lift metric. Attributed source normalization
and local bad share: Alpöge / Claude / Anthropic, Apache-2.0, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. Uncompiled. -/
noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module LinearMap Submodule
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma Fits.m47_good_rank [WeilData E] {g c} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ)
    {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)),Q (.single x 1)⟫_ℂ=
      ofReal c*S.amplitudeSum .univ x.1 s y.1 (x.2,y.2))
    (hg : ∀ i, IsCentralProj (g i))
    (hb : ∀ i, ((1-g i).coeff 1).re≤(S.b^8)⁻¹/2)
    (hc : 0<c) :
    (1-5*(S.b^4)⁻¹)*(S.columnDim:ℝ) ≤
      (finrank ℂ (ρ.asAlgebraHom (piTensorElem g)).range:ℝ) := by
  classical
  obtain ⟨t,ht,hu,hgram⟩ := Fits.m21_normalized_gram hρ hQ hc
  let A := t • Q
  let R := ρ.asAlgebraHom (piTensorElem g)
  have hbad := Fits.m21_bad_mass hρ A hu hg hb
  have h := m47_good_image_rank A R (EuclideanSpace.basisFun (S.Classes × S.BesselCoord) ℂ)
  have hcard : (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)):ℝ) = S.columnDim := by
    simp [Filling.columnDim,Fintype.card_prod]
  have h' : (S.columnDim:ℝ) - (∑ i, ‖(A.adjoint ∘ₗ A - 1) (.single i 1)‖) -
      (∑ i, ‖ρ.asAlgebraHom (1-piTensorElem g) (A (.single i 1))‖^2) ≤
      (finrank ℂ (R ∘ₗ A).range:ℝ) := by
    simpa [hcard, R, EuclideanSpace.basisFun_apply, map_sub, map_one] using h
  have hle : (finrank ℂ (R ∘ₗ A).range:ℝ)≤finrank ℂ R.range := by
    exact_mod_cast Submodule.finrank_mono (LinearMap.range_comp_le_range R A)
  change ∑ i, ‖(A.adjoint ∘ₗ A - 1) (.single i 1)‖ ≤ (S.b^4)⁻¹*S.columnDim at hgram
  nlinarith only [h',hgram,hbad,hle]
end Filling

open Filling
namespace Data
variable {P} (D : Data P)

/-- Actual row dimension inequality; the finite group algebra rewrite is
borrowed from M21 and the original source's definition-only rewrite. -/
lemma m47_actual_row_rank_candidate :
    (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤ D.rowDim := by
  have hcol : finrank ℂ D.Column=D.filling.columnDim := by
    rw [D.columnCoords.finrank_eq]
    simp [Filling.columnDim]
  have h := Fits.m47_good_rank (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel))
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀)] at h
  · simpa only [←hcol,filling] using h
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀,goodTupleFamilies,tupleIdem,Finset.prod_univ_sum,Fintype.prod_sigma]; rfl

lemma m47_actual_positive_row_candidate : 0<D.rowDim := by
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  have hc' : 0<(finrank ℂ D.Column:ℝ) := by exact_mod_cast hc
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hb4 : (5:ℝ)<D.b^4 := by
    have H := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at H
    linarith
  have he : 5*(D.b^4)⁻¹<1 := by
    rw [←div_eq_mul_inv]
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa using hb4)
  exact_mod_cast (mul_pos (sub_pos.mpr he) hc').trans_le D.m47_actual_row_rank_candidate
end Data

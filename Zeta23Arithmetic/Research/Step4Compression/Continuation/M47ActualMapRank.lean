import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M21PreSpreadCandidates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24SourceRankTransport

/-!
M47: retain the rank of each literal projected Poincare map.

The independent literal expectations were frozen in commit
e7d644a733554b784d97940821125b3f6a0f6efb before this candidate was written.
This file is CANDIDATE_UNCOMPILED until the assigned verification process
checks it. It is a supplemental physical-map nonzero prerequisite, not
an affordability, enough-forms, or proof-acceptance receipt.

F1/F2 give a lower bound for the image of the good frame. The nonzero
normalizing scalar, the actual column equivalence, the central principal
action, and the nonzero group-order scalar preserve its rank. The source
F4 comap estimate then pays at most c/(1000*b^4) for ramification.

The retained source normalization, local bad share, finite group algebra
reindexing, and ramification estimates are attributed to Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. No F3, row mass, old spread, or old row-positive theorem value
is used in the intended proof path. A declaration-level closure audit is
still required to certify that exclusion.
-/

noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module LinearMap Submodule
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Keep the image rank supplied by the kernel argument, before weakening
it to the rank of the ambient good projector. -/
private lemma Fits.m47_frame_image_rank_r3 [WeilData E] {g c} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ)
    {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)),Q (.single x 1)⟫_ℂ=
      ofReal c*S.amplitudeSum .univ x.1 s y.1 (x.2,y.2))
    (hg : ∀ i, IsCentralProj (g i))
    (hb : ∀ i, ((1-g i).coeff 1).re≤(S.b^8)⁻¹/2)
    (hc : 0<c) :
    (1-5*(S.b^4)⁻¹)*(S.columnDim:ℝ) ≤
      (finrank ℂ ((ρ.asAlgebraHom (piTensorElem g)) ∘ₗ Q).range:ℝ) := by
  classical
  obtain ⟨t,ht,hu,hgram⟩ := Fits.m21_normalized_gram hρ hQ hc
  let A := t • Q
  let R := ρ.asAlgebraHom (piTensorElem g)
  have hbad := Fits.m21_bad_mass hρ A hu hg hb
  have h := m47_good_image_rank A R
    (EuclideanSpace.basisFun (S.Classes × S.BesselCoord) ℂ)
  have hcard : (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)):ℝ) =
      S.columnDim := by
    simp [Filling.columnDim,Fintype.card_prod]
  have h' : (S.columnDim:ℝ) -
      (∑ i, ‖(A.adjoint ∘ₗ A - 1) (.single i 1)‖) -
      (∑ i, ‖ρ.asAlgebraHom (1-piTensorElem g) (A (.single i 1))‖^2) ≤
      (finrank ℂ (R ∘ₗ A).range:ℝ) := by
    rw [← hcard, map_sub, map_one]
    simpa only [EuclideanSpace.basisFun_apply] using h
  change ∑ i, ‖(A.adjoint ∘ₗ A - 1) (.single i 1)‖ ≤
    (S.b^4)⁻¹*S.columnDim at hgram
  have hbound : (1-5*(S.b^4)⁻¹)*(S.columnDim:ℝ) ≤
      (finrank ℂ (R ∘ₗ A).range:ℝ) := by
    nlinarith only [h',hgram,hbad]
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hmap : R ∘ₗ A = (t:ℂ) • (R ∘ₗ Q) := by
    apply LinearMap.ext
    intro x
    change R (t • Q x) = (t:ℂ) • R (Q x)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t (Q x), map_smul]
  rw [hmap, LinearMap.range_smul _ _ ht0] at hbound
  exact hbound

end Filling

open Filling
namespace Data
variable {P} (D : Data P)

/-- The literal unshifted good image, with the original column map. -/
private lemma m47_actual_good_image_rank_r3 :
    (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤
      (finrank ℂ (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) ∘ₗ
        D.poincare).range:ℝ) := by
  have hcol : finrank ℂ D.Column=D.filling.columnDim := by
    rw [D.columnCoords.finrank_eq]
    simp [Filling.columnDim]
  have h := Fits.m47_frame_image_rank_r3 (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦
    (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
      (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
      D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
      (filling.eq_1 D ▸ D.le_of_hasLogBound))
    (measureReal_pos_of_isLevel (K := D.chosenLevel))
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀)] at h
  · let R := (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀
    have hrange : (R ∘ₗ D.poincare).range =
        (R ∘ₗ D.filling_fits.poincareMap.1).range := by
      change ((R ∘ₗ D.filling_fits.poincareMap.1) ∘ₗ
        D.columnCoords.toLinearMap).range = _
      rw [LinearMap.range_comp]
      have he : D.columnCoords.toLinearMap.range=⊤ :=
        LinearMap.range_eq_top.mpr D.columnCoords.surjective
      rw [he,Submodule.map_top]
    change (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤
      (finrank ℂ (R ∘ₗ D.poincare).range:ℝ)
    rw [hcol,hrange]
    exact h
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀,goodTupleFamilies,tupleIdem,Finset.prod_univ_sum,Fintype.prod_sigma]; rfl

/-- Every central principal translate preserves the same actual good
image rank, including the group-order scalar in goodProjTranslate. -/
private lemma m47_actual_unramified_image_rank_r3 (s : D.G) :
    (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤
      (finrank ℂ (D.goodProjTranslate s ∘ₗ D.poincare).range:ℝ) := by
  classical
  let ρ := D.principalRep (D.spaceY 0)
  let R := ρ.asAlgebraHom D.e₀
  let B : ↥D.Column →ₗ[ℂ] ↥D.rows := D.goodProjTranslate s ∘ₗ D.poincare
  let κ : ℂ := Nat.card D.G
  let e : D.principalForms (D.spaceY 0) ≃ₗ[ℂ] D.principalForms (D.spaceY 0) :=
    LinearEquiv.ofBijective (ρ s) (ρ.apply_bijective s)
  have hκ : κ≠0 := by dsimp [κ]; exact_mod_cast (Nat.card_pos (α:=D.G)).ne'
  have hcomm (x : D.principalForms (D.spaceY 0)) : R (ρ s x)=ρ s (R x) := by
    have h := (D.isCentralProj_e₀.2.commute (MonoidAlgebra.of ℂ _ s)).map ρ.asAlgebraHom
    have he : ρ s * R = R * ρ s := by
      simpa [R,Representation.asAlgebraHom_of] using h.eq
    exact (congrArg (fun A : End ℂ (D.principalForms (D.spaceY 0)) => A x) he).symm
  have hmap : D.rows.subtype ∘ₗ B = κ • ((ρ s) ∘ₗ (R ∘ₗ D.poincare)) := by
    apply LinearMap.ext
    intro x
    change κ • R (ρ s (D.poincare x)) = κ • ρ s (R (D.poincare x))
    exact congrArg (fun y => κ • y) (hcomm (D.poincare x))
  have hrange : B.range.map D.rows.subtype =
      ((R ∘ₗ D.poincare).range).map e.toLinearMap := by
    calc
      _ = (D.rows.subtype ∘ₗ B).range := (LinearMap.range_comp _ _).symm
      _ = ((ρ s) ∘ₗ (R ∘ₗ D.poincare)).range := by
        rw [hmap,LinearMap.range_smul _ _ hκ]
      _ = ((R ∘ₗ D.poincare).range).map e.toLinearMap := by
        change ((ρ s) ∘ₗ (R ∘ₗ D.poincare)).range =
          ((R ∘ₗ D.poincare).range).map (ρ s)
        exact LinearMap.range_comp _ _
  have hrank : finrank ℂ B.range = finrank ℂ (R ∘ₗ D.poincare).range := by
    rw [← Submodule.finrank_map_subtype_eq D.rows B.range,hrange]
    exact e.finrank_map_eq _
  change (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤ (finrank ℂ B.range:ℝ)
  rw [hrank]
  exact D.m47_actual_good_image_rank_r3

/-- F1/F2 and the actual F4 comap loss give a positive rank proportion for
every literal ramified projected Poincare map. -/
lemma m47_actual_projected_rank_lower_candidate (s : D.G) :
    (1-(5001/1000:ℝ)*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤
      (finrank ℂ (D.projectedPoincare s).range:ℝ) := by
  let B : ↥D.Column →ₗ[ℂ] ↥D.rows := D.goodProjTranslate s ∘ₗ D.poincare
  have hbase := D.m47_actual_unramified_image_rank_r3 s
  change (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ) ≤ (finrank ℂ B.range:ℝ) at hbase
  have hr := m24_actual_gain_of_comap D (⊥ : Submodule ℂ D.rows) s
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (K := ℂ) (V := ↥D.Column) (V₂ := ↥D.rows) B
  have hdim' : (finrank ℂ B.range:ℝ)+finrank ℂ B.ker=finrank ℂ D.Column := by
    exact_mod_cast hdim
  have hker : ((⊥ : Submodule ℂ D.rows).comap B) = B.ker := rfl
  change (finrank ℂ D.Column:ℝ)-finrank ℂ ((⊥ : Submodule ℂ D.rows).comap B)-_≤_ at hr
  rw [hker] at hr
  have hR : (⊥ : Submodule ℂ D.rows) ⊔ (D.projectedPoincare s).range =
      (D.projectedPoincare s).range := bot_sup_eq (D.projectedPoincare s).range
  have hdimR := congrArg (fun K : Submodule ℂ D.rows => finrank ℂ ↥K) hR
  rw [hdimR] at hr
  have hr' : (finrank ℂ D.Column:ℝ)-finrank ℂ B.ker-
      D.f*(D.N-1:ℝ)⁻¹*finrank ℂ D.Column ≤ finrank ℂ (D.projectedPoincare s).range := by
    simpa only [finrank_bot,Nat.cast_zero,sub_zero] using hr
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hf : (D.f:ℝ)≤D.b/1000 := D.le_of_hasLogBound
  have hN : D.b^9≤(D.N:ℝ)-1 := le_sub_iff_add_le.mpr D.le_of_hasLogBound
  have hram := m24_ramification_scalar D.b D.f D.N (finrank ℂ D.Column)
    (by linarith) (by positivity) (by positivity) hN hf
  have hcharge : (finrank ℂ D.Column:ℝ)/(1000*D.b^4) =
      (1/1000:ℝ)*(D.b^4)⁻¹*finrank ℂ D.Column := by
    rw [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hcharge] at hram
  nlinarith only [hbase,hr',hdim',hram]

/-- The original column coordinates are nontrivial, and the source scale
b >= 1000 makes the retained rank proportion strictly positive. -/
lemma m47_actual_projected_rank_pos_candidate (s : D.G) :
    0 < finrank ℂ (D.projectedPoincare s).range := by
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  have hc' : 0<(finrank ℂ D.Column:ℝ) := by exact_mod_cast hc
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hb4 : (5001/1000:ℝ)<D.b^4 := by
    have H := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at H
    linarith
  have he : (5001/1000:ℝ)*(D.b^4)⁻¹<1 := by
    rw [←div_eq_mul_inv]
    exact (div_lt_iff₀ (by positivity)).mpr hb4
  exact_mod_cast (mul_pos (sub_pos.mpr he) hc').trans_le
    (D.m47_actual_projected_rank_lower_candidate s)

/-- A nonzero-map prerequisite on the literal map, without a selected
coordinate matrix or a claimed physical pivot. -/
lemma m47_actual_projected_ne_zero_candidate (s : D.G) : D.projectedPoincare s ≠ 0 := by
  intro hz
  have hp := D.m47_actual_projected_rank_pos_candidate s
  have hr : (D.projectedPoincare s).range = ⊥ := LinearMap.range_eq_bot.mpr hz
  rw [hr,finrank_bot] at hp
  exact (Nat.lt_irrefl 0) hp

end Data

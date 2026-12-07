/-
M24 candidate source instantiation. The finite-group reindex is adapted
from the definition-only rewrite in the attributed FillingTheorem.lean,
Alpöge / Claude / Anthropic, Apache-2.0; upstream lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. The original spread proof value
is not used. All proof bodies in this package require actual elaboration.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24FillingPreimage
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24SourceRankTransport

noncomputable section
open Filling Module Submodule Finset LinearMap Parameters Real Complex
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- The pre-ramification comap bound on the literal source maps. The
positive row dimension and stronger dimension ratio are part of the output. -/
lemma Data.m24_literal_preimage_candidate {P} (D : Data P) :
    0<D.rowDim ∧ (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ)≤D.rowDim ∧
    ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare)) := by
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  have hcol : finrank ℂ D.Column=D.filling.columnDim := by
    rw [D.columnCoords.finrank_eq]
    simp [Filling.columnDim]
  have hcols : 0<(D.filling.columnDim:ℝ) := by
    rw [← hcol]; exact_mod_cast hc
  have h := Fits.m24_centered_comap (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel))
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀), Shape.r,
    card_rowIndex, ← Nat.card_congr (.piCurry _)] at h
  · obtain ⟨hd,hdc,hpre⟩ := h D.finrank_rows_le_mass hcols
    refine ⟨by exact_mod_cast hd,by simpa [← hcol,filling] using hdc,?_⟩
    intro F
    obtain ⟨s,hs⟩ := hpre F
    let B := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
      D.principalRep _ (Sigma.uncurry s) ∘ₗ D.filling_fits.poincareMap.1
    let κ : ℂ := Nat.card D.G
    have hκ : κ≠0 := by
      dsimp [κ]
      exact_mod_cast (Nat.card_pos (α:=D.G)).ne'
    have hb : D.goodProjTranslate (Sigma.uncurry s) ∘ₗ D.poincare=
      κ • (B ∘ₗ D.columnCoords.toLinearMap) := by
      apply LinearMap.ext
      intro x
      rfl
    have hcomap : F.comap (D.goodProjTranslate (Sigma.uncurry s) ∘ₗ D.poincare)=
        (F.comap B).comap D.columnCoords.toLinearMap := by
      rw [hb]
      ext x
      simp only [Submodule.mem_comap,LinearMap.smul_apply,LinearMap.comp_apply]
      constructor
      · intro hx
        simpa [smul_smul,hκ] using F.smul_mem κ⁻¹ hx
      · exact F.smul_mem κ
    have hdim : finrank ℂ (F.comap (D.goodProjTranslate (Sigma.uncurry s) ∘ₗ D.poincare))=
      finrank ℂ (F.comap B) := by
      rw [hcomap]
      exact (D.columnCoords.ofSubmodule' (F.comap B)).finrank_eq
    -- Keep the original Filling group action and the literal Data action
    -- separate until their coordinate maps have been identified.
    let reindex : D.filling.GRes →* D.G :=
      .mk' (fun x i => x i.fst i.snd) (by tauto)
    let A := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
      ((D.principalRep (D.spaceY 0)).comp reindex) s ∘ₗ D.filling_fits.poincareMap.1
    have hAB : A = B := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (by rfl)
    have hrow : finrank ℂ D.rows = D.rowDim := rfl
    have hscale : D.filling.b = D.b := rfl
    -- Expose only the scalar dimension and the original comap, avoiding
    -- simp's asymmetric unfolding of rangeRestrict into codRestrict.
    change ((D.filling.columnDim:ℝ)/(finrank ℂ D.rows:ℝ))*
        ((finrank ℂ D.rows:ℝ)-finrank ℂ F-
          Real.sqrt (19*(D.filling.b^4)⁻¹*(finrank ℂ D.rows:ℝ)*
            ((finrank ℂ D.rows:ℝ)-finrank ℂ F))-
          2*(D.filling.b^4)⁻¹*(finrank ℂ D.rows:ℝ)) ≤
        (D.filling.columnDim:ℝ)-finrank ℂ (F.comap A) at hs
    rw [hrow, hscale, hAB] at hs
    refine ⟨Sigma.uncurry s,?_⟩
    rw [hdim,hcol]
    exact hs
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀,goodTupleFamilies,tupleIdem,Finset.prod_univ_sum,Fintype.prod_sigma]; rfl

/-- Candidate for the exact actual direct-enough supplier type. It depends
on the uncompiled M21/M23/M24 proof bodies, not on the old spread theorem.
No formal qualification or registry admission is implied. -/
lemma Data.m24_exact_enough_candidate {P} (D : Data P) : ExactEnough D := by
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  obtain ⟨hd,hdc,hpre⟩ := D.m24_literal_preimage_candidate
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hdc' : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_right
      (show 1-6*(D.b^4)⁻¹≤1-5*(D.b^4)⁻¹ by
        linarith [show 0≤(D.b^4)⁻¹ by positivity])
      (show 0≤(finrank ℂ D.Column:ℝ) by positivity)
    exact h.trans hdc
  exact m24_exact_enough_of_preimage P D hc hd hb hdc' hpre

/-- Actual strong M23 selection candidate: do not discard the better
translate and defect prices when returning the exact old enough type. -/
lemma Data.m24_strong_selection_candidate {P} (D : Data P) :
    ∃ t : Finset D.G,
      (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
      (1-104/D.b^4)*D.rowDim≤finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) := by
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  obtain ⟨hd,hdc,hpre⟩ := D.m24_literal_preimage_candidate
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hdc' : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_right
      (show 1-6*(D.b^4)⁻¹≤1-5*(D.b^4)⁻¹ by
        linarith [show 0≤(D.b^4)⁻¹ by positivity])
      (show 0≤(finrank ℂ D.Column:ℝ) by positivity)
    exact h.trans hdc
  exact m24_strong_selection_of_preimage P D hc hd hb hdc' hpre

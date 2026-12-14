import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42FillingTrace
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24SourceRankTransport

/-! M42 literal Data join. The source group/e0 reindex is adapted from
M24LiteralDataPreimage and retained FillingTheorem (Alpöge / Claude /
Anthropic, Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207).
No arbitrary coordinate metric is introduced. Uncompiled. -/

noncomputable section
open Filling Module Submodule Finset LinearMap Parameters Real Complex Fint Fintype
open scoped InnerProductSpace BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

/-- Keep the ambient Hilbert carrier abstract until the actual row subspace
is supplied; all nested range instances are inherited from that subspace. -/
private theorem m42_nested_row_charge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V)
    {κ : Type*} [Fintype κ] (R L : Submodule ℂ W) (hLR : L ≤ R)
    (z : κ → W) (hz : Orthonormal ℂ z) :
    (∑ j, ‖R.starProjection (z j)‖^2) ≤
      (∑ j, ‖L.starProjection (z j)‖^2) +
        ((finrank ℂ R : ℝ) - finrank ℂ L) := by
  exact m42_nested_test_charge R L hLR z hz

/-- Literal pre-ramification ranges: changing the column coordinates and
multiplying by the nonzero group order does not change the row range. -/
lemma m42_unramified_trace_candidate :
    0<D.rowDim ∧ 0<finrank ℂ D.Column ∧
    ∀ (n : ℕ) (z : Fin n → D.rows), Orthonormal ℂ z →
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((n:ℝ)-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*n)-(D.b^4)⁻¹*D.rowDim)≤
      (∑ s : D.G,∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.goodProjTranslate s ∘ₗ D.poincare).range‖^2)/
        (Fintype.card D.G:ℝ) := by
  classical
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  have hcol : finrank ℂ D.Column=D.filling.columnDim := by
    rw [D.columnCoords.finrank_eq]
    simp [Filling.columnDim]
  have hcols : 0<(D.filling.columnDim:ℝ) := by rw [←hcol]; exact_mod_cast hc
  have h := Fits.m42_unramified_trace (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel))
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀), Shape.r,
    card_rowIndex, ← Nat.card_congr (.piCurry _)] at h
  · obtain ⟨hd,htrace⟩ := h D.finrank_rows_le_mass hcols
    refine ⟨hd,hc,?_⟩
    intro n z hz
    let equiv : D.G ≃ D.filling.GRes :=
      Equiv.piCurry (fun i (w : D.ChosenPlace i) => GL D.RowIndex (ResField (D.chosen ⟨i,w⟩)))
    let B (s : D.filling.GRes) := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
      D.principalRep _ (Sigma.uncurry s) ∘ₗ D.filling_fits.poincareMap.1
    let κ : ℂ := Nat.card D.G
    have hκ : κ≠0 := by dsimp [κ]; exact_mod_cast (Nat.card_pos (α:=D.G)).ne'
    have hb (s : D.filling.GRes) : D.goodProjTranslate (Sigma.uncurry s) ∘ₗ D.poincare=
        κ • (B s ∘ₗ D.columnCoords.toLinearMap) := by
      apply LinearMap.ext
      intro x
      rfl
    have hr (s : D.filling.GRes) : (D.goodProjTranslate (Sigma.uncurry s) ∘ₗ D.poincare).range=(B s).range := by
      rw [hb,LinearMap.range_smul _ _ hκ,LinearMap.range_comp]
      have he : D.columnCoords.toLinearMap.range=⊤ :=
        LinearMap.range_eq_top.mpr D.columnCoords.surjective
      rw [he,Submodule.map_top]
    have hv := htrace n z hz
    change _ ≤ (∑ s : D.filling.GRes,∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (B s).range‖^2)/_ at hv
    simp_rw [←hr] at hv
    have hsum : (∑ s : D.filling.GRes,∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.goodProjTranslate (Sigma.uncurry s) ∘ₗ D.poincare).range‖^2)=
        ∑ s : D.G,∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.goodProjTranslate s ∘ₗ D.poincare).range‖^2 := by
      exact equiv.symm.sum_comp (fun s : D.G=>∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.goodProjTranslate s ∘ₗ D.poincare).range‖^2)
    have hcard : Fintype.card D.filling.GRes=Fintype.card D.G := Fintype.card_congr equiv.symm
    rw [hsum,hcard] at hv
    rw [hcol]
    exact hv
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀,goodTupleFamilies,tupleIdem,Finset.prod_univ_sum,Fintype.prod_sigma]; rfl

/-- The literal ramified ranges are nested in the literal unramified ones,
with the source comap loss charged at the zero row subspace. -/
lemma m42_actual_range_loss (s : D.G) :
    (D.projectedPoincare s).range≤(D.goodProjTranslate s ∘ₗ D.poincare).range ∧
    ((finrank ℂ (D.goodProjTranslate s ∘ₗ D.poincare).range:ℝ)-
      finrank ℂ (D.projectedPoincare s).range)≤
      (finrank ℂ D.Column:ℝ)/(1000*D.b^4) := by
  let B : ↥D.Column →ₗ[ℂ] ↥D.rows := D.goodProjTranslate s ∘ₗ D.poincare
  have hle : (D.projectedPoincare s).range≤B.range := by
    rw [m24_actual_ramified_range D s]
    rintro y ⟨x,rfl⟩
    exact ⟨D.ramifyingOp .univ x,rfl⟩
  have hr := m24_actual_gain_of_comap D (⊥ : Submodule ℂ D.rows) s
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (K := ℂ) (V := ↥D.Column) (V₂ := ↥D.rows) B
  have hdim' : (finrank ℂ B.range:ℝ)+finrank ℂ B.ker=finrank ℂ D.Column := by exact_mod_cast hdim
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
  refine ⟨hle,?_⟩
  change (finrank ℂ B.range:ℝ)-finrank ℂ (D.projectedPoincare s).range≤_
  linarith only [hr',hdim',hram]

/-- Actual Petersson averaged test inequality with the full single-charge
constant 1001/1000. This is the literal missing M28 -> M35 join. -/
lemma m42_actual_trace_candidate :
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    0<D.rowDim ∧ 0<finrank ℂ D.Column ∧ 1000≤D.b ∧
    ∀ (n : ℕ) (z : Fin n → D.rows), Orthonormal ℂ z →
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((n:ℝ)-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*n)-(1001/1000:ℝ)*(D.b^4)⁻¹*D.rowDim)≤
      (∑ s : D.G,∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.projectedPoincare s).range‖^2)/
        (Fintype.card D.G:ℝ) := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨hd,hc,htrace⟩ := D.m42_unramified_trace_candidate
  have hb : 1000≤D.b := D.le_of_hasLogBound
  refine ⟨hd,hc,hb,?_⟩
  intro n z hz
  have hcard : 0<(Fintype.card D.G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hs (s : D.G) : (∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.goodProjTranslate s ∘ₗ D.poincare).range‖^2)≤
      (∑ j,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.projectedPoincare s).range‖^2)+
        (finrank ℂ D.Column:ℝ)/(1000*D.b^4) := by
    obtain ⟨hle,hloss⟩ := D.m42_actual_range_loss s
    let R : Submodule ℂ D.rows := (D.goodProjTranslate s ∘ₗ D.poincare).range
    let L : Submodule ℂ D.rows := (D.projectedPoincare s).range
    have hLR : L ≤ R := hle
    have hcharge := m42_nested_row_charge D.rows R L hLR z hz
    have hcost : ((finrank ℂ R : ℝ) - finrank ℂ L) ≤
        (finrank ℂ D.Column:ℝ)/(1000*D.b^4) := hloss
    exact hcharge.trans (add_le_add le_rfl hcost)
  have hsum := Finset.sum_le_sum (fun s (_ : s∈univ)=>hs s)
  rw [Finset.sum_add_distrib] at hsum
  have hmean := div_le_div_of_nonneg_right hsum hcard.le
  have hconst : (∑ s : D.G,(finrank ℂ D.Column:ℝ)/(1000*D.b^4))=
      (Fintype.card D.G:ℝ)*((finrank ℂ D.Column:ℝ)/(1000*D.b^4)) := by simp
  rw [hconst,add_div] at hmean
  have hcancel : (Fintype.card D.G:ℝ)*((finrank ℂ D.Column:ℝ)/(1000*D.b^4))/(Fintype.card D.G:ℝ)=
      (finrank ℂ D.Column:ℝ)/(1000*D.b^4) := by field_simp [hcard.ne'] <;> ring
  rw [hcancel] at hmean
  have hd0 : (D.rowDim:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hb0 : D.b≠0 := by linarith
  have hident : ((finrank ℂ D.Column:ℝ)/D.rowDim)*((n:ℝ)-
      Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*n)-(1001/1000:ℝ)*(D.b^4)⁻¹*D.rowDim)=
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((n:ℝ)-Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*n)-
        (D.b^4)⁻¹*D.rowDim)-(finrank ℂ D.Column:ℝ)/(1000*D.b^4) := by
    have hq : (1001/1000:ℝ) = 1+1/1000 := by norm_num
    rw [hq]
    simpa only [one_mul] using
      m24_scalar_charge_identity (finrank ℂ D.Column) D.rowDim D.b n
        (Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*n)) 1 hd0 hb0
  calc
    _ = _ := hident
    _ ≤ _ := (sub_le_iff_le_add.mpr ((htrace n z hz).trans hmean))
end Data

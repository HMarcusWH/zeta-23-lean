import Zeta23Arithmetic.Research.Step4Compression.Continuation.M23ActualRankReceiver

/-!
M24: source quotient rank, exact ramification transport, and direct selection.
Source identity and retained arithmetic estimates credited to Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. No old spread or enough-forms theorem value is invoked here.
The normalized preimage bound remains an explicit premise of the last receiver.
-/

noncomputable section
open Module Classical Complex Finset Fintype LinearMap Submodule Parameters Real
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Quotient rank in a form that avoids choosing any matrix metric. -/
theorem m24_quotient_rank {C W : Type*} [AddCommGroup C] [Module ℂ C]
    [Module.Finite ℂ C] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (B : C →ₗ[ℂ] W) (F : Submodule ℂ W) :
    (finrank ℂ ↥(F⊔B.range):ℝ)-finrank ℂ F =
      (finrank ℂ C:ℝ)-finrank ℂ (F.comap B) := by
  let S := F⊔B.range
  let T := F.mkQ ∘ₗ S.subtype
  let U := F.mkQ ∘ₗ B
  have hr : T.range=U.range := by
    dsimp [T,U,S]
    rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.range_comp,
      Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq]
  have hk : T.ker.map S.subtype=F := by
    dsimp [T,S]
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.map_comap_eq,
      Submodule.range_subtype,inf_eq_right.mpr le_sup_left]
  have ht : finrank ℂ T.ker=finrank ℂ F := by
    rw [← Submodule.finrank_map_subtype_eq S T.ker,hk]
  have hu : U.ker=F.comap B := by
    simp only [U,LinearMap.ker_comp,Submodule.ker_mkQ]
  have h1 := T.finrank_range_add_finrank_ker
  have h2 := U.finrank_range_add_finrank_ker
  rw [hr,ht] at h1
  rw [hu] at h2
  have h1' : (finrank ℂ U.range:ℝ)+finrank ℂ F=finrank ℂ S := by exact_mod_cast h1
  have h2' : (finrank ℂ U.range:ℝ)+finrank ℂ (F.comap B)=finrank ℂ C := by exact_mod_cast h2
  change (finrank ℂ S:ℝ)-finrank ℂ F=(finrank ℂ C:ℝ)-finrank ℂ (F.comap B)
  linarith only [h1',h2']

/-- The nonzero seesaw scalar does not change the actual projected range.
The ramifying operator need not be self-adjoint or an orthogonal projector. -/
theorem m24_actual_ramified_range (D : Data P) (s : D.G) :
    (D.projectedPoincare s).range =
      (D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.ramifyingOp .univ).range := by
  let B := D.goodProjTranslate s ∘ₗ D.poincare
  have h : (D.scaledInclusion).range=D.ramifiedColumns := by
    simp [Data.scaledInclusion,range_smul,Units.ne_zero]
  change (B ∘ₗ D.scaledInclusion).range=(B ∘ₗ D.ramifyingOp .univ).range
  rw [LinearMap.range_comp,LinearMap.range_comp,h]
  rfl

/-- Actual source ramification loss on the very same quotient rank. -/
theorem m24_actual_gain_of_comap (D : Data P) (F : Submodule ℂ D.rows) (s : D.G) :
    (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))-
      D.f*(D.N-1:ℝ)⁻¹*finrank ℂ D.Column ≤
      (finrank ℂ ↥(F⊔(D.projectedPoincare s).range):ℝ)-finrank ℂ F := by
  let B : ↥D.Column →ₗ[ℂ] D.rows := D.goodProjTranslate s ∘ₗ D.poincare
  let R : ↥D.Column →ₗ[ℂ] ↥D.Column := D.ramifyingOp .univ
  have hc : (finrank ℂ (F.comap (B ∘ₗ D.ramifyingOp .univ)):ℝ)≤
      finrank ℂ (F.comap B)+D.f*(D.N-1:ℝ)⁻¹*finrank ℂ D.Column := by
    have hcomap : F.comap (B ∘ₗ R) = (F.comap B).comap R := rfl
    change (finrank ℂ (F.comap (B ∘ₗ R)):ℝ) ≤ _
    rw [hcomap]
    dsimp [R]
    simpa [Data.card_piPlaces] using
      (D.ramifyingOp_finrank_comap_and_short .univ (F.comap B)).1
  have hr := m24_quotient_rank (C := ↥D.Column) (W := D.rows) (B ∘ₗ R) F
  change (finrank ℂ ↥(F⊔(B ∘ₗ D.ramifyingOp .univ).range):ℝ)-finrank ℂ F =
    (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (B ∘ₗ D.ramifyingOp .univ)) at hr
  have he : (B ∘ₗ D.ramifyingOp .univ).range=(D.projectedPoincare s).range :=
    (m24_actual_ramified_range D s).symm
  rw [he] at hr
  change (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap B)-
      D.f*(D.N-1:ℝ)⁻¹*finrank ℂ D.Column ≤ _
  linarith only [hc,hr]

/-- Much smaller actual ramification charge: f<=b/1000, N-1>=b^9.
The source scale verification is explicit rather than assumed by the caller. -/
theorem m24_ramification_scalar (b f N c : ℝ)
    (hb : 1≤b) (hf : 0≤f) (hc : 0≤c) (hN : b^9≤N-1)
    (hf' : f≤b/1000) : f*(N-1)⁻¹*c≤c/(1000*b^4) := by
  have hb0 : 0<b := by linarith
  have hn : 0<N-1 := (pow_pos hb0 _).trans_le hN
  have hpow : b^5≤b^9 := by
    exact pow_le_pow_right₀ hb (by norm_num)
  have h1 : f*(1000*b^4)≤N-1 := calc
    _ ≤ (b/1000)*(1000*b^4) := mul_le_mul_of_nonneg_right hf' (by positivity)
    _ = b^5 := by ring
    _ ≤ _ := hpow.trans hN
  have h2 : f/(N-1)≤1/(1000*b^4) :=
    (div_le_div_iff₀ hn (by positivity)).mpr (by simpa using h1)
  rw [← div_eq_mul_inv]
  calc
    _ ≤ (1/(1000*b^4))*c := mul_le_mul_of_nonneg_right h2 hc
    _ = _ := by ring

/-- The 19/20 gain has sufficient unused margin for two Gram charges
and the actual ramification charge. Keeps the M23 real target unchanged. -/
theorem m24_paid_gain (c d t e x : ℝ) (hc : 0<c) (hd : 0<d)
    (ht : 0≤t) (he : 0≤e)
    (hx : (c/d)*(t-Real.sqrt (19*e*d*t)-(2+1/1000)*e*d)≤x) :
    (19/20:ℝ)*(c/d)*(t-103*e*d)≤x := by
  have hroot : Real.sqrt (19*e*d*t)≤t/20+95*e*d := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (t/20-95*e*d)]⟩
  have hm := mul_le_mul_of_nonneg_left
    (show (19/20:ℝ)*(t-103*e*d)≤t-Real.sqrt (19*e*d*t)-(2+1/1000)*e*d by
      nlinarith [hroot,mul_nonneg he hd.le]) (div_nonneg hc.le hd.le)
  calc
    _ = (c/d)*((19/20:ℝ)*(t-103*e*d)) := by ring
    _ ≤ _ := hm.trans hx

/-- Scalar charge cancellation with the common square-root value abstracted.
Keeping the radical opaque to field_simp avoids normalization of dependent row data. -/
theorem m24_scalar_charge_identity (c d b τ r q : ℝ)
    (hd : d ≠ 0) (hb : b ≠ 0) :
    (c/d)*(τ-r-(q+1/1000)*(b^4)⁻¹*d) =
      (c/d)*(τ-r-q*(b^4)⁻¹*d)-c/(1000*b^4) := by
  field_simp [hd,hb] <;> ring

/-- Actual distinct-index gain, retaining the strong M23 scalar target. -/
theorem m24_distinct_paid_gain_of_preimage (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hpre : ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))) :
    ∀ t : Finset D.G,
      (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range):ℝ)<(1-103/D.b^4)*D.rowDim →
      ∃ i∉t, (19/20:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim)*
        ((1-103/D.b^4)*D.rowDim-finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range))≤
        (finrank ℂ ↥(⨆ s ∈ insert i t,(D.projectedPoincare s).range):ℝ)-
          finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) := by
  classical
  have hc0 : 0<(finrank ℂ D.Column:ℝ) := by exact_mod_cast hc
  have hd0 : 0<(D.rowDim:ℝ) := by exact_mod_cast hd
  have hb0 : 0<D.b := by linarith
  have hf : (D.f:ℝ)≤D.b/1000 := D.le_of_hasLogBound
  have hn : D.b^9≤(D.N:ℝ)-1 := le_sub_iff_add_le.mpr D.le_of_hasLogBound
  have hram := m24_ramification_scalar D.b D.f D.N (finrank ℂ D.Column)
    (by linarith) (by positivity) hc0.le hn hf
  intro t ht
  let F : Submodule ℂ D.rows := ⨆ s ∈ t, (D.projectedPoincare s).range
  obtain ⟨s,hs⟩ := hpre F
  have hr := m24_actual_gain_of_comap D F s
  let a : ℝ := (finrank ℂ D.Column:ℝ)/D.rowDim
  let e : ℝ := (D.b^4)⁻¹
  let τ : ℝ := (D.rowDim:ℝ)-finrank ℂ F
  have hτ : 0≤τ := by dsimp [τ]; exact sub_nonneg.mpr (by exact_mod_cast Submodule.finrank_le F)
  have he : 0≤e := by dsimp [e]; positivity
  have hpaid : a*(τ-Real.sqrt (19*e*D.rowDim*τ)-(2+1/1000)*e*D.rowDim)≤
      (finrank ℂ ↥(F⊔(D.projectedPoincare s).range):ℝ)-finrank ℂ F := by
    have hidentity : a*(τ-Real.sqrt (19*e*D.rowDim*τ)-(2+1/1000)*e*D.rowDim)=
        a*(τ-Real.sqrt (19*e*D.rowDim*τ)-2*e*D.rowDim)-
          (finrank ℂ D.Column:ℝ)/(1000*D.b^4) :=
      m24_scalar_charge_identity (finrank ℂ D.Column) D.rowDim D.b τ
        (Real.sqrt (19*e*D.rowDim*τ)) 2 hd0.ne' hb0.ne'
    change a*(τ-Real.sqrt (19*e*D.rowDim*τ)-2*e*D.rowDim)≤_ at hs
    calc
      _ = _ := hidentity
      _ ≤ _ := (sub_le_sub hs hram).trans hr
  have hg := m24_paid_gain (finrank ℂ D.Column) D.rowDim τ e _ hc0 hd0 hτ he hpaid
  have heq : τ-103*e*D.rowDim=(1-103/D.b^4)*D.rowDim-finrank ℂ F := by
    dsimp [τ,e]; ring
  rw [heq] at hg
  have hpos : 0<(19/20:ℝ)*a*((1-103/D.b^4)*D.rowDim-finrank ℂ F) := by
    exact mul_pos (mul_pos (by norm_num) (div_pos hc0 hd0)) (sub_pos.mpr ht)
  refine ⟨s,?_,?_⟩
  · intro hm
    have hsub : (D.projectedPoincare s).range≤F := le_iSup_of_le s (le_iSup_of_le hm le_rfl)
    rw [sup_eq_left.mpr hsub,sub_self] at hg
    exact (not_le_of_gt hpos) hg
  · have hinsert : (⨆ i ∈ insert s t, (D.projectedPoincare i).range) =
        F ⊔ (D.projectedPoincare s).range := by
      apply le_antisymm
      · refine iSup_le fun i => iSup_le fun hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact le_sup_right
        · have hmem : (D.projectedPoincare i).range ≤ F :=
            le_iSup_of_le i (le_iSup_of_le hi le_rfl)
          exact hmem.trans le_sup_left
      · refine sup_le ?_ ?_
        · change (⨆ i ∈ t, (D.projectedPoincare i).range) ≤ _
          exact iSup_le fun i => iSup_le fun hi =>
            le_iSup_of_le i (le_iSup_of_le (Finset.mem_insert.mpr (Or.inr hi)) le_rfl)
        · exact le_iSup_of_le s (le_iSup_of_le (Finset.mem_insert.mpr (Or.inl rfl)) le_rfl)
    change (19/20:ℝ)*a*((1-103/D.b^4)*D.rowDim-finrank ℂ F)≤
      (finrank ℂ ↥(⨆ i ∈ insert s t,(D.projectedPoincare i).range):ℝ)-finrank ℂ F
    rw [hinsert]
    exact hg


/-- Exact historical enough-forms contract, without an extra spectral premise. -/
theorem m24_exact_enough_of_preimage (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hdc : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim)
    (hpre : ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))) :
    ExactEnough D := by
  exact m23_exact_enough_of_paid_gain P D hc hd hb hdc
    (m24_distinct_paid_gain_of_preimage P D hc hd hb hpre)

/-- Preserve the actual stronger selected set for the downstream 12L budget. -/
theorem m24_strong_selection_of_preimage (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hdc : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim)
    (hpre : ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))) :
    ∃ t : Finset D.G,
      (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
      (1-104/D.b^4)*D.rowDim≤finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) := by
  classical
  exact m23_direct_selection D.G (fun t => finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range))
    D.b (finrank ℂ D.Column) D.rowDim hb (by exact_mod_cast hc) (by exact_mod_cast hd) hdc
    (m24_distinct_paid_gain_of_preimage P D hc hd hb hpre)

end Zeta23Arithmetic.Research.Step4Compression.Continuation

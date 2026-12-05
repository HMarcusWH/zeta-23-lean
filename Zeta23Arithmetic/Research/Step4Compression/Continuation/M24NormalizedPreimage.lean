/-
M24 normalized Hilbert-space proof candidate. Retains the attributed
finrank_sub_le_re_inner_dyadSum inequality and dyadSum identity from
Alpöge / Claude / Anthropic, Apache-2.0. No old spread proof value.
All F1-F3 premises are exposed; actual arithmetic normalization is a
separate source-instantiation obligation. Uncompiled.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24DyadGeometry

noncomputable section
open Module Classical Complex EuclideanSpace Finset Fintype InnerProductSpace
  LinearMap Submodule OrthonormalBasis Real
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The actual preimage inequality can be used without converting the
dyad tensors to matrices. The bad map is the genuine orthogonal complement
projection. All Hilbert space inputs refer to the SAME translated frame. -/
theorem m24_normalized_preimage {ι I V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Nonempty I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (P : I → EuclideanSpace ℂ ι →ₗ[ℂ] V)
    (W : Submodule ℂ V) (e : ℝ)
    (hc : 0<Fintype.card ι) (he : 0≤e) (he' : 5*e<1)
    (hgram : ∀ s, ∑ i, ‖((P s).adjoint ∘ₗ P s-1) (.single i 1)‖≤e*Fintype.card ι)
    (hbad : ∀ s, ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2≤4*e*Fintype.card ι)
    (henergy : ‖((Fintype.card I:ℝ)⁻¹) • ∑ s,
      dyadSum (stdOrthonormalBasis ℂ V) (fun i => P s (.single i 1))‖^2≤
        (1+9*e)*(Fintype.card ι:ℝ)^2/finrank ℂ W) :
    0<finrank ℂ W ∧ (1-5*e)*(Fintype.card ι:ℝ)≤finrank ℂ W ∧
    ∀ F : Submodule ℂ W, ∃ s : I,
      ((Fintype.card ι:ℝ)/(finrank ℂ W:ℝ))*((finrank ℂ W:ℝ)-finrank ℂ F-
        Real.sqrt (19*e*finrank ℂ W*((finrank ℂ W:ℝ)-finrank ℂ F))-
        2*e*finrank ℂ W)≤
      (Fintype.card ι:ℝ)-finrank ℂ (F.comap (W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s)) := by
  let dι : DecidableEq ι := inferInstance
  classical
  have hdec : Classical.decEq ι = dι := Subsingleton.elim _ _
  -- Transport the actual basis vectors, not their hidden instance arguments.
  have hsingle (i : ι) :
      @EuclideanSpace.single ι ℂ Complex.instRCLike (Classical.decEq ι) i 1 =
      @EuclideanSpace.single ι ℂ Complex.instRCLike dι i 1 :=
    congrArg (fun dec : DecidableEq ι => @EuclideanSpace.single ι ℂ Complex.instRCLike dec i 1) hdec
  let c : ℝ := Fintype.card ι
  let d : ℝ := finrank ℂ W
  let B (s : I) := W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s
  let R := Wᗮ.starProjection.toLinearMap
  let b := stdOrthonormalBasis ℂ V
  let u (s : I) := dyadSum b (fun i => P s (.single i 1))
  let U := ((Fintype.card I:ℝ)⁻¹) • ∑ s,u s
  let v (A : Submodule ℂ V) := dyadSum b (fun i => (stdOrthonormalBasis ℂ A i : V))
  have hc0 : 0<c := by dsimp [c]; exact_mod_cast hc
  have htotal (s : I) := m24_frame_total (P s) (e*c) (hgram s)
  have hmass (s : I) (A : Submodule ℂ V) : (⟪u s,v A⟫_ℂ).re=
      ∑ i, ‖A.orthogonalProjectionOnto (P s (.single i 1))‖^2 :=
    m24_dyad_projection_mass A _
  have hpre (s : I) (F : Submodule ℂ W) :
      (finrank ℂ (F.comap (B s)):ℝ)-e*c-
        ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2≤
        (⟪u s,v (F.map W.subtype)⟫_ℂ).re := by
    have H := finrank_sub_le_re_inner_dyadSum b (P s) R
      (F.comap (B s)) (F.map W.subtype) (ε := e*c)
      (by simpa only [hsingle, c] using hgram s) (fun x hx => by
        have hx' : B s x∈F := hx
        change P s x-Wᗮ.starProjection (P s x)∈F.map W.subtype
        rw [W.starProjection_orthogonal_val,sub_sub_cancel]
        exact ⟨B s x,hx',rfl⟩)
    simp only [hsingle] at H
    simpa [R,u,v,c,hsingle] using H
  let s0 : I := Classical.choice inferInstance
  have h0 := hpre s0 (⊥ : Submodule ℂ W)
  have hb0 := hbad s0
  have hker : ((⊥ : Submodule ℂ W).comap (B s0))=(B s0).ker := rfl
  rw [hker] at h0
  have hz : (⟪u s0,v ((⊥ : Submodule ℂ W).map W.subtype)⟫_ℂ).re=0 := by
    rw [hmass]; simp
  rw [hz] at h0
  have hdim := (B s0).finrank_range_add_finrank_ker
  have hdim' : (finrank ℂ (B s0).range:ℝ)+finrank ℂ (B s0).ker=c := by
    dsimp [c]; exact_mod_cast (show finrank ℂ (B s0).range+finrank ℂ (B s0).ker=
      Fintype.card ι by simpa using hdim)
  have hle : (finrank ℂ (B s0).range:ℝ)≤d := by dsimp [d]; exact_mod_cast Submodule.finrank_le _
  have hdc : (1-5*e)*c≤d := by linarith only [h0,hb0,hdim',hle]
  have hd0 : 0<d := (mul_pos (sub_pos.mpr he') hc0).trans_le hdc
  have hd0Nat : 0 < finrank ℂ W := by
    have hd0Real : (0 : ℝ) < (finrank ℂ W : ℝ) := hd0
    exact_mod_cast hd0Real
  refine ⟨hd0Nat,hdc,?_⟩
  have hsplit (s : I) : (⟪u s,v W⟫_ℂ).re+
      ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2=
        ∑ i, ‖P s (.single i 1)‖^2 := by
    rw [hmass,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (norm_sq_eq_add_norm_sq_projection _ W).symm
  have hgood (s : I) : (1-5*e)*c≤(⟪u s,v W⟫_ℂ).re := by
    linarith only [hsplit s,(htotal s).1,hbad s]
  have hcard : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  -- The same real-scalar inner mean calculation as M42TraceMean.
  -- State it once for an arbitrary dyad test, not only subspace dyads.
  have havg (Y : _) : (⟪U,Y⟫_ℂ).re=
      (∑ s,(⟪u s,Y⟫_ℂ).re)/(Fintype.card I:ℝ) := by
    change (⟪((Fintype.card I : ℝ)⁻¹) • (∑ s, u s), Y⟫_ℂ).re = _
    calc
      _ = (((Fintype.card I : ℝ)⁻¹) • ⟪∑ s, u s, Y⟫_ℂ).re := by
        exact congrArg Complex.re (inner_smul_left_eq_smul (𝕜 := ℂ) (∑ s, u s) Y ((Fintype.card I : ℝ)⁻¹))
      _ = _ := by
        rw [sum_inner]
        simp [Complex.smul_re, Complex.re_sum, div_eq_mul_inv, mul_comm]
  have hUW : (1-5*e)*c≤(⟪U,v W⟫_ℂ).re := by
    rw [havg (v W)]
    apply (le_div_iff₀ hcard).mpr
    simpa [mul_comm] using Finset.sum_le_sum (fun s (_ : s∈univ) => hgood s)
  intro F
  let A := F.map W.subtype
  have hA : A≤W := by
    rintro x ⟨y,hy,rfl⟩; exact y.2
  have hf : finrank ℂ A=finrank ℂ F := Submodule.finrank_map_subtype_eq W F
  have hfd : (finrank ℂ A:ℝ)≤d := by dsimp [d]; exact_mod_cast Submodule.finrank_mono hA
  have hW : ‖v W‖^2=d := by
    rw [@norm_sq_eq_re_inner ℂ]; exact m24_nested_dyads W W le_rfl
  have hF : ‖v A‖^2=(finrank ℂ A:ℝ) := by
    rw [@norm_sq_eq_re_inner ℂ]; exact m24_nested_dyads A A le_rfl
  have hWF : (⟪v W,v A⟫_ℂ).re=(finrank ℂ A:ℝ) := by
    exact (inner_re_symm (𝕜 := ℂ) (v W) (v A)).trans (m24_nested_dyads A W hA)
  have hcen := m24_centered_missing_mass U (v W) (v A) c d (finrank ℂ A) e hc0 hd0 he hfd
    hW hF hWF henergy hUW
  have havg' : (⟪U,v W-v A⟫_ℂ).re=
      (∑ s,(⟪u s,v W-v A⟫_ℂ).re)/(Fintype.card I:ℝ) := havg (v W-v A)
  obtain ⟨s,hs⟩ : ∃ s : I,(⟪U,v W-v A⟫_ℂ).re≤(⟪u s,v W-v A⟫_ℂ).re := by
    by_contra! H
    have h := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun s (_ : s∈univ) => H s)
    have h' : (∑ s,(⟪u s,v W-v A⟫_ℂ).re) <
        (Fintype.card I:ℝ)*(⟪U,v W-v A⟫_ℂ).re := by simpa using h
    rw [havg'] at h'
    have heq : (Fintype.card I:ℝ)*((∑ s,(⟪u s,v W-v A⟫_ℂ).re)/(Fintype.card I:ℝ))=
        ∑ s,(⟪u s,v W-v A⟫_ℂ).re := by field_simp [hcard.ne']
    rw [heq] at h'
    exact (lt_irrefl _) h'
  have hp := hpre s F
  have hm := hsplit s
  have htot := (htotal s).2
  simp only [inner_sub_right, Complex.sub_re] at hcen hs
  rw [hf] at hcen
  change (finrank ℂ (F.comap (B s)):ℝ)-e*c-
      ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2≤
      (⟪u s,v A⟫_ℂ).re at hp
  change ∑ i, ‖P s (.single i 1)‖^2 ≤ c+e*c at htot
  have hmassBound := hcen.trans hs
  have hpay : (c/d)*(d-finrank ℂ F-Real.sqrt (19*e*d*(d-finrank ℂ F)))-2*e*c≤
      c-finrank ℂ (F.comap (B s)) := by
    linarith only [hmassBound,hp,hm,htot]
  have hcharge : (c/d)*(2*e*d)=2*e*c := by
    calc
      (c/d)*(2*e*d) = c*(2*e)*(d/d) := by ring
      _ = 2*e*c := by rw [div_self hd0.ne']; ring
  refine ⟨s,?_⟩
  change (c/d)*(d-finrank ℂ F-Real.sqrt (19*e*d*(d-finrank ℂ F))-2*e*d)≤
      c-finrank ℂ (F.comap (B s))
  rw [mul_sub,hcharge]
  exact hpay

end Zeta23Arithmetic.Research.Step4Compression.Continuation

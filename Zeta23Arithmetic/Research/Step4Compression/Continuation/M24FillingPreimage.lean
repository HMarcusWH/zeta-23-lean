/-
M24 actual Filling normalization candidate: central good projector,
unitary translates and positive-type energy at the same normalized frame.
Adapted source fragments from Alpöge / Claude / Anthropic, Apache-2.0,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
No old spread, row-positive or enough-forms theorem value. Uncompiled.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M21PreSpreadCandidates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24NormalizedPreimage

noncomputable section
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module LinearMap Submodule
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The actual source-level comap estimate in the original group and column
coordinates. Uses the normalized Gram, bad mass and energy fragments. No
extra spectral or lifted-metric hypothesis. Source-specific Data reindexing
is still a separate formal transport after this candidate. -/
lemma Fits.m24_centered_comap [WeilData E] {g c} [Module.Finite ℂ V]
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
    (hcols : 0<(S.columnDim:ℝ)) :
    let R := ρ.asAlgebraHom (piTensorElem g)
    let d := (finrank ℂ R.range:ℝ)
    let e := (S.b^4)⁻¹
    0<d ∧ (1-5*e)*S.columnDim≤d ∧
    ∀ F : Submodule ℂ R.range, ∃ s : S.GRes,
      (S.columnDim/d)*(d-finrank ℂ F-Real.sqrt (19*e*d*(d-finrank ℂ F))-2*e*d)≤
        (S.columnDim:ℝ)-finrank ℂ (F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q)) := by
  classical
  let R := ρ.asAlgebraHom (piTensorElem g)
  let W := R.range
  let d : ℝ := finrank ℂ W
  let e : ℝ := (S.b^4)⁻¹
  have G := IsCentralProj.piTensorElem hg
  obtain ⟨t,ht,hu,hgram⟩ := Fits.m21_normalized_gram hρ hQ hc
  let P := t • Q
  let P' (s : S.GRes) := ρ s ∘ₗ P
  have hbad := Fits.m21_bad_mass hρ P hu hg hb
  have henergy := Fits.m21_normalized_energy P hu
  have hd : 0<finrank ℂ W := Fits.m21_positive_range hρ hQ hg hb hc hcols
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast hd
  have hidem : IsIdempotentElem R := G.1.map ρ.asAlgebraHom
  have hsym (x y : V) : ⟪R x,y⟫_ℂ=⟪x,R y⟫_ℂ :=
    G.self_adjoint ρ 1 (innerₛₗ ℂ) hρ x y
  have hfix (x : V) (hx : x∈W) : R x=x := by
    obtain ⟨z,rfl⟩ := hx
    have H := congrArg (fun A : Module.End ℂ V => A z) hidem
    simpa [Module.End.mul_apply] using H
  have hproj (x : V) : W.starProjection x=R x :=
    W.eq_starProjection_of_mem_of_inner_eq_zero ⟨x,rfl⟩ (fun w hw => by
      rw [inner_sub_left,hsym,hfix w hw,sub_self])
  have heq : W.orthogonalProjectionOnto.toLinearMap=R.rangeRestrict := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hproj x)
  have hcomm (s : S.GRes) (x : V) : R (ρ s x)=ρ s (R x) := by
    have h := (G.2.commute (MonoidAlgebra.of ℂ _ s)).map ρ.asAlgebraHom
    have h' : (ρ s)*R=R*(ρ s) := by simpa [R,asAlgebraHom_of] using h.eq
    exact (congrArg (fun A : Module.End ℂ V => A x) h').symm
  have hnorm (s : S.GRes) (x : V) : ‖ρ s x‖=‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,hρ]
  have hgram' (s : S.GRes) : ∑ i, ‖((P' s).adjoint ∘ₗ P' s-1) (.single i 1)‖≤
      e*Fintype.card (S.Classes × S.BesselCoord) := by
    have h : (P' s).adjoint ∘ₗ P' s=P.adjoint ∘ₗ P := by
      apply LinearMap.ext
      intro x
      apply ext_inner_left ℂ
      intro y
      simpa only [P',LinearMap.comp_apply,LinearMap.adjoint_inner_right] using hρ s (P y) (P x)
    rw [h]
    simpa [e,Filling.columnDim,Fintype.card_prod] using hgram
  have hbad' (s : S.GRes) : ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P' s (.single i 1))‖^2≤
      4*e*Fintype.card (S.Classes × S.BesselCoord) := by
    have h (x : V) : Wᗮ.starProjection (ρ s x)=ρ s (ρ.asAlgebraHom (1-piTensorElem g) x) := by
      rw [W.starProjection_orthogonal_val,hproj,hcomm,← map_sub]
      simp [R]
    simpa [P',← Submodule.coe_orthogonalProjectionOnto_apply,h,hnorm,e,Filling.columnDim,
      Fintype.card_prod] using hbad
  let u (s : S.GRes) := dyadSum (stdOrthonormalBasis ℂ V) (fun i => P' s (.single i 1))
  have htype a b : ⟪u a,u b⟫_ℂ=energy (S.amplitudeSum .univ) {a⁻¹*b} := by
    simp [u,P',inner_dyadSum,hu,energy,sum_filter,norm_sq_eq,sum_prod_type,
      sum_div,div_pow,@sum_comm S.Classes _ S.BesselCoord,@sum_comm S.GRes]
  have hsum : ‖∑ s,u s‖^2=(Fintype.card S.GRes:ℝ)*∑ s,energy (S.amplitudeSum .univ) {s} := by
    rw [@norm_sq_eq_re_inner ℂ,inner_sum_sum_eq_card_mul _ htype]
    simp [← Complex.ofReal_sum]
  have hcard : 0<(Fintype.card S.GRes:ℝ) := by exact_mod_cast Fintype.card_pos
  have hmean : ‖((Fintype.card S.GRes:ℝ)⁻¹) • ∑ s,u s‖^2=
      (∑ s : S.GRes,energy (S.amplitudeSum .univ) {s})/(Fintype.card S.GRes:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,hsum]
    field_simp [hcard.ne']; <;> ring
  have hmass : 0 < mass E 𝔰.r := mass_pos
  have hdeg := S.besselDegree_pos
  have hd' : d≤(Fintype.card S.GRes:ℝ)*S.besselDegree*mass E 𝔰.r := by
    simpa [d,W,R,Nat.card_eq_fintype_card] using hD
  have henergy' : ‖((Fintype.card S.GRes:ℝ)⁻¹) • ∑ s,u s‖^2≤
      (1+9*e)*(Fintype.card (S.Classes × S.BesselCoord):ℝ)^2/d := by
    rw [hmean]
    have hE := div_le_div_of_nonneg_right henergy hcard.le
    simp only [mainEnergy,Filling.columnDim,Fintype.card_prod,Nat.cast_mul] at hE ⊢
    have heq' : ((1+9/S.b^4)*((Fintype.card S.Classes:ℝ)*Fintype.card S.BesselCoord)^2/
      (S.besselDegree*mass E 𝔰.r))/(Fintype.card S.GRes:ℝ)=
      (1+9*e)*((Fintype.card S.Classes:ℝ)*Fintype.card S.BesselCoord)^2/
        ((Fintype.card S.GRes:ℝ)*S.besselDegree*mass E 𝔰.r) := by
      dsimp [e]; field_simp [hcard.ne',hmass.ne',hdeg.ne']; <;> ring
    -- Preserve the exact |G| normalization rather than absorbing it into c.
    calc
      _ ≤ _ := hE
      _ = _ := heq'
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd0 hd'
  have hc' : 0<Fintype.card (S.Classes × S.BesselCoord) := by
    exact_mod_cast (show 0<(Fintype.card (S.Classes × S.BesselCoord):ℝ) by
      simpa [Filling.columnDim,Fintype.card_prod] using hcols)
  have he : 0≤e := by dsimp [e]; positivity
  have he' : 5*e<1 := by
    dsimp [e]; rw [mul_inv_eq_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) S.thousand_le_b 4
    norm_num at h
    linarith
  obtain ⟨hd'',hdc,hpre⟩ := m24_normalized_preimage P' W e hc' he he' hgram' hbad' henergy'
  refine ⟨hd0,by simpa [Filling.columnDim,Fintype.card_prod,d,W,R] using hdc,?_⟩
  intro F
  obtain ⟨s,hs⟩ := hpre F
  have ht0 : (t:ℂ)≠0 := by exact_mod_cast ht
  have hmap : W.orthogonalProjectionOnto.toLinearMap ∘ₗ P' s=
      (t:ℂ) • (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q) := by
    rw [heq]
    apply LinearMap.ext
    intro x
    simp [P',P,map_smul_of_tower,Complex.ofReal_smul]
  have hcomap : F.comap (W.orthogonalProjectionOnto.toLinearMap ∘ₗ P' s)=
      F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q) := by
    rw [hmap]
    ext x
    simp only [Submodule.mem_comap,LinearMap.smul_apply]
    constructor
    · intro hx
      simpa [smul_smul,ht0] using F.smul_mem (t:ℂ)⁻¹ hx
    · exact F.smul_mem (t:ℂ)
  rw [hcomap] at hs
  exact ⟨s,by simpa [Filling.columnDim,Fintype.card_prod,d,W,R] using hs⟩

end Filling

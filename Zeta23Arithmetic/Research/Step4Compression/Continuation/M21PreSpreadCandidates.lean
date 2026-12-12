/-
PR333 M21 source-level extraction, not compiled.
Adapted source fragments: Levent Alpöge / Claude / Anthropic, Apache-2.0,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207;
Zeta23Arithmetic/New/Filling/Moments.lean and FillingTheorem.lean at
94e116ce8c0976054a875e5806157b505629664b.
The normalization and the amplitude calculation are attributed proof
fragments, not new independent foundational arithmetic. The old spread
and row-positive theorem values are NOT used.
-/
import Zeta23Arithmetic.New.Filling.FillingTheorem

open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Extract the normalized pairing and pre-spread Gram defect directly
from the identity Bessel term and its complement. The donor's spread
conclusion is not a premise or proof value. -/
lemma Fits.m21_normalized_gram [WeilData E] {c} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
      ofReal c * S.amplitudeSum .univ x.1 s y.1 (x.2,y.2)) (hc : 0<c) :
    ∃ t : ℝ, t≠0 ∧
      let P := t • Q
      (∀ a b x y, ⟪ρ b (P (.single y 1)), ρ a (P (.single x 1))⟫_ℂ =
        S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume) ∧
      (∑ x, ‖(P.adjoint ∘ₗ P-1) (.single x 1)‖ ≤ (S.b^4)⁻¹*S.columnDim) := by
  apply S.of_size_bounds
  intros
  obtain ⟨t,ht⟩ := (isSquare_iff.2 (mul_pos hc S.unipCovolume_pos).le).inv
  let P := t • Q
  have ht0 : t≠0 := by
    intro h
    subst t
    simp [hc.ne',S.unipCovolume_pos.ne'] at ht
  have hu a b x y : ⟪ρ b (P (.single y 1)), ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume := hρ a⁻¹ .. ▸ by
    simp [← End.mul_apply, ← map_mul, P, ← mul_assoc, ← ofReal_mul, ← ht, hQ, field, hc.ne']
  refine ⟨t,ht0,hu,?_⟩
  have B := S.amplitudeSum_split .univ (S.ratMiddle E).besselSᶜ
  refine Eq.trans_le ?_ (S.sum_norm_amplitudeSum_le 0 (.one_sub ⟨.zero,by simp⟩))
  congr! 2
  ext
  rw [← basisFun_inner, EuclideanSpace.basisFun_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, Module.End.one_apply, inner_sub_right, LinearMap.adjoint_inner_right]
  have hpair a b := hu 1 1 a b
  simp only [map_one, Module.End.one_apply, inv_one, one_mul] at hpair
  rw [hpair]
  have hν : (S.unipCovolume : ℂ) ≠ 0 := by exact_mod_cast S.unipCovolume_pos.ne'
  simp [inner_single_left, amplitudeSum_besselS_one, ite_div, add_div, B, apply_ite, hν,
    Finsupp.single_apply, MonoidAlgebra.one_def] <;> grind

/-- Extract the positive-type energy at the literal normalized frame.
This states the remaining source join using actual amplitudes, not a
new surrogate random family. -/
lemma Fits.m21_normalized_energy [WeilData E] [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V)
    (hu : ∀ a b x y, ⟪ρ b (P (.single y 1)), ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume) :
    ∑ s : S.GRes, energy (S.amplitudeSum .univ) {s} ≤
      (1+9/S.b^4)*S.mainEnergy := by
  apply S.of_size_bounds
  intros
  let u (s : S.GRes) := dyadSum (stdOrthonormalBasis ℂ V)
    (fun x : S.Classes × S.BesselCoord => ρ s (P (.single x 1)))
  have hpos : ∀ s : S.GRes, 0 ≤ energy (S.amplitudeSum .univ) {s} :=
    fun _ => by unfold energy; positivity
  have htype a b : ⟪u a,u b⟫_ℂ = energy (S.amplitudeSum .univ) {a⁻¹*b} := by
    simp [u, inner_dyadSum, hu, energy, sum_filter, norm_sq_eq, sum_prod_type,
      sum_div, div_pow, @sum_comm S.Classes _ S.BesselCoord, @sum_comm S.GRes]
  have hset : ∀ Ω, ∑ s with s ∈ Ω, energy (S.amplitudeSum .univ) {s} ≤
      energy (S.amplitudeSum .univ) Ω := by
    intro Ω
    apply le_of_eq
    simp [energy, sum_filter, sum_prod_type, sum_div,
      @sum_comm S.Classes _ S.BesselCoord, @sum_comm S.GRes]
  simpa using sum_le_of_positive_type hpos u htype ∅ (fun _ ↦
    ⟨⊤,1,by simp⟩) hset nofun

/-- Both central bad-type contributions at the same normalized frame.
The residual from multiplying the two commuting bad projectors has
nonnegative trace, so it is subtracted, not double counted. -/
lemma Fits.m21_bad_mass [WeilData E] {g} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ)
    (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V)
    (hu : ∀ a b x y, ⟪ρ b (P (.single y 1)),ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum .univ x.1 (a⁻¹*b) y.1 (x.2,y.2)/S.unipCovolume)
    (hg : ∀ i, IsCentralProj (g i))
    (hb : ∀ i, ((1-g i).coeff 1).re ≤ (S.b^8)⁻¹/2) :
    ∑ x : S.Classes × S.BesselCoord,
      ‖ρ.asAlgebraHom (1-piTensorElem g) (P (.single x 1))‖^2 ≤
        4*(S.b^4)⁻¹*S.columnDim := by
  apply S.of_size_bounds
  intros
  have G := IsCentralProj.piTensorElem hg
  have B := S.amplitudeSum_split .univ (S.ratMiddle E).besselSᶜ
  have o i := (hg i).one_sub
  have pr {z} (hz : IsCentralProj z) y : ⟪_, _⟫_ℂ = _ :=
    (hz.self_adjoint ρ 1 (innerₛₗ ℂ) hρ y _).trans
      congr(⟪y, $(hz.1.map ρ.asAlgebraHom) y⟫_ℂ)
  let mass (z : MonoidAlgebra ℂ S.GRes) : ℝ :=
    ∑ x : S.Classes × S.BesselCoord,
      (⟪P (.single x 1), ρ.asAlgebraHom z (P (.single x 1))⟫_ℂ).re
  have hmass {z : MonoidAlgebra ℂ S.GRes} (hz : IsCentralProj z) :
      mass z = ∑ x : S.Classes × S.BesselCoord,
        ‖ρ.asAlgebraHom z (P (.single x 1))‖^2 := by
    unfold mass
    apply Finset.sum_congr rfl
    intro x hx
    rw [← pr hz (P (.single x 1))]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hsingle (i : Fin 2) :
      mass (piTensorElem (Pi.mulSingle i (1-g i))) ≤
        2*(S.b^4)⁻¹*S.columnDim := by
    have hh := add_le_add (S.re_trace_besselS_le (o i) (hb i))
      ((sum_norm_amplitudeSum_le i (o i)).trans'
        (sum_le_sum fun a _ ↦ (PiLp.norm_apply_le _ a).trans' (re_le_norm _)))
    simp [mass,add_div,B,mul_add,mul_sum, @sum_comm (_ × _),
      asAlgebraHom_piTensorElem_mulSingle, asAlgebraHom_eq_sum (ρ.comp _),
      by simpa using (hu · 1)] at hh ⊢
    linarith only [hh]
  have hidentity : piTensorElem (1-g ·) =
      (∑ i, piTensorElem (Pi.mulSingle i (1-g i)))-(1-piTensorElem g) := by
    ext
    simp [← map_one piTensorElem,-map_one]
    ring
  have hsplit : mass (piTensorElem (1-g ·)) =
      mass (piTensorElem (Pi.mulSingle 0 (1-g 0))) +
        mass (piTensorElem (Pi.mulSingle 1 (1-g 1))) -
          mass (1-piTensorElem g) := by
    rw [hidentity, Fin.sum_univ_two]
    simp only [mass,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
      inner_sub_right,inner_add_right,Complex.sub_re,Complex.add_re,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hnon : 0 ≤ mass (piTensorElem (1-g ·)) := by
    rw [hmass (.piTensorElem o)]
    positivity
  rw [← hmass G.one_sub]
  linarith only [hsingle 0,hsingle 1,hsplit,hnon]

/-- Positive row range from F1 and F2, before the original spread proof.
The normalized Gram diagonal is tested on each unit column directly.
The conclusion is not obtained by evaluating an old spread theorem. -/
lemma Fits.m21_positive_range [WeilData E] {g c} [Module.Finite ℂ V]
    {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ)
    {Q : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)),Q (.single x 1)⟫_ℂ =
      ofReal c*S.amplitudeSum .univ x.1 s y.1 (x.2,y.2))
    (hg : ∀ i, IsCentralProj (g i))
    (hb : ∀ i, ((1-g i).coeff 1).re≤(S.b^8)⁻¹/2)
    (hc : 0<c) (hcols : 0<(S.columnDim:ℝ)) :
    0<finrank ℂ (ρ.asAlgebraHom (piTensorElem g)).range := by
  obtain ⟨t,ht,hu,hgram⟩ := Fits.m21_normalized_gram hρ hQ hc
  let P := t • Q
  have hbad := Fits.m21_bad_mass hρ P hu hg hb
  by_contra! hn
  have hbot : (ρ.asAlgebraHom (piTensorElem g)).range=⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  have hz : ρ.asAlgebraHom (piTensorElem g)=0 := LinearMap.range_eq_bot.mp hbot
  have hR : ρ.asAlgebraHom (1-piTensorElem g)=1 := by simp [hz]
  let J := P.adjoint ∘ₗ P - 1
  have htrace (x : S.Classes × S.BesselCoord) :
      1-‖P (.single x 1)‖^2 ≤ ‖J (.single x 1)‖ := by
    let u : EuclideanSpace ℂ (S.Classes × S.BesselCoord) := .single x 1
    have hu1 : ‖u‖=1 := by simp [u]
    have hPu : (⟪P u,P u⟫_ℂ).re=‖P u‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have huu : (⟪u,u⟫_ℂ).re=1 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm.trans (by simp only [hu1,one_pow])
    have hi : (⟪u,J u⟫_ℂ).re=‖P u‖^2-1 := by
      simp only [J,LinearMap.sub_apply,LinearMap.comp_apply,Module.End.one_apply,
        inner_sub_right,Complex.sub_re,LinearMap.adjoint_inner_right,hPu,huu]
    have hh := Complex.re_le_norm (-⟪u,J u⟫_ℂ)
    rw [Complex.neg_re,norm_neg,hi] at hh
    have hn := norm_inner_le_norm (𝕜 := ℂ) u (J u)
    rw [hu1,one_mul] at hn
    change 1-‖P u‖^2 ≤ ‖J u‖
    linarith only [hh,hn]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => htrace x)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
  have hdim : (Fintype.card (S.Classes × S.BesselCoord):ℝ)=S.columnDim := by
    simp [Filling.columnDim,Fintype.card_prod]
  rw [hdim] at hsum
  have hgram' : ∑ x, ‖J (.single x 1)‖ ≤ (S.b^4)⁻¹*S.columnDim := hgram
  simp only [hR,Module.End.one_apply] at hbad
  have hb0 : 0<S.b := by linarith [S.thousand_le_b]
  have he : 5*(S.b^4)⁻¹<1 := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hb4 := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) S.thousand_le_b 4
    norm_num at hb4
    linarith
  nlinarith only [hsum,hgram',hbad,mul_pos (sub_pos.mpr he) hcols]

end Filling

open Filling Module Submodule

/-- Actual row-positivity candidate: transport the pre-spread source
result through the finite group reindexing used by the source data.
The reindexing is copied as an attributed definition-only rewrite;
none of the old spread or row-positive theorem values is invoked. -/
lemma Data.m21_rowdim_pos_candidate {P} (D : Data P) : 0<D.rowDim := by
  have hcols : 0<(D.filling.columnDim:ℝ) := by
    have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
    rw [D.columnCoords.finrank_eq] at hc
    exact_mod_cast (show 0<D.filling.columnDim by simpa [Filling.columnDim] using hc)
  have h := Fits.m21_positive_range (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel)) hcols
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀)] at h
  · exact h
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀,goodTupleFamilies,tupleIdem,Finset.prod_univ_sum,Fintype.prod_sigma]; rfl

open Submodule Module Finset

/-- Actual ramifying-comap source at the zero subspace. This exposes the
kernel loss directly and does not invoke any spread theorem. -/
lemma Data.m21_ramifying_kernel_loss {P} (D : Data P) :
    (finrank ℂ (LinearMap.ker (D.ramifyingOp .univ)):ℝ) ≤
      D.f * (D.N-1:ℝ)⁻¹ * finrank ℂ D.Column := by
  have h := (D.ramifyingOp_finrank_comap_and_short .univ ⊥).1
  have hplaces : (Finset.univ : Finset D.piPlaces).card = D.f := by
    rw [Finset.card_univ,Fintype.card_coe,card_piPlaces]
  change (finrank ℂ (Submodule.comap (D.ramifyingOp .univ) ⊥):ℝ) ≤ _
  rw [finrank_bot,Nat.cast_zero,zero_add,hplaces] at h
  exact h

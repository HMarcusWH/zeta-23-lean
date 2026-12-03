import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

noncomputable section
open Matrix Module
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

private theorem projector_psd {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hH : Pᴴ=P) (hI : P*P=P) : P.PosSemidef := by
  simpa only [hH,hI] using Matrix.posSemidef_conjTranspose_mul_self P

private theorem complement_idem {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hI : P*P=P) : (1-P)*(1-P)=1-P := by
  calc
    _ = 1-P-P+P*P := by noncomm_ring
    _ = 1-P := by rw [hI]; abel

private theorem complement_psd {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hH : Pᴴ=P) (hI : P*P=P) : (1-P).PosSemidef :=
  projector_psd (by simp [Matrix.conjTranspose_sub,hH]) (complement_idem hI)

theorem trace_projector {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hI : P*P=P) : P.trace.re=(P.rank:ℝ) := by
  classical
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,hI]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr h).trace
  rw [Matrix.trace_toLin'_eq] at ht
  change P.trace = ((Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℕ) : ℂ) at ht
  simpa [Matrix.rank] using congrArg Complex.re ht

/-- S3.01 in orthonormal coordinates. Noninjective maps contribute their
actual ranks, not the ambient column dimension. -/
theorem average_range_projection_psd_le_one
    (d c : ℕ) (I : Type*) [Fintype I] [Nonempty I]
    (T : I → Matrix (Fin d) (Fin c) ℂ)
    (P : I → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, IsRangeProjection (P i) (LinearMap.range (T i).mulVecLin)) :
    let C := averageProjection P
    C.IsHermitian ∧ C.PosSemidef ∧ (1-C).PosSemidef ∧
      C.trace.re=(∑ i, ((T i).rank:ℝ))/(Fintype.card I:ℝ) := by
  classical
  let a := (Fintype.card I:ℝ)⁻¹
  have ha : 0≤a := by positivity
  have hc : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : (averageProjection P).PosSemidef :=
    (Matrix.posSemidef_sum Finset.univ
      (fun i _=>projector_psd (hP i).1 (hP i).2.1)).smul ha
  have hsum : (∑ i : I, (1-P i)) =
      (Fintype.card I:ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)-∑ i,P i := by
    rw [Finset.sum_sub_distrib]
    congr 1
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, hij]
  have heq : a • (∑ i : I, (1-P i))=1-averageProjection P := by
    rw [hsum,smul_sub,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    rfl
  have hcomp : (1-averageProjection P).PosSemidef := by
    rw [← heq]
    exact (Matrix.posSemidef_sum Finset.univ
      (fun i _=>complement_psd (hP i).1 (hP i).2.1)).smul ha
  refine ⟨hpos.isHermitian,hpos,hcomp,?_⟩
  have htr : ∀ i, (P i).trace.re=((T i).rank:ℝ) := by
    intro i
    rw [trace_projector _ (hP i).2.1]
    change (finrank ℂ (LinearMap.range (P i).mulVecLin):ℝ) =
      (finrank ℂ (LinearMap.range (T i).mulVecLin):ℝ)
    rw [(hP i).2.2]
  simp [averageProjection,Matrix.trace_smul,Matrix.trace_sum,Complex.re_sum,htr,
    div_eq_mul_inv,mul_comm]

/-- Trace of a PSD contraction is at most its rank, with the eigenvalue
multiplicities counted on the full finite coordinate set. -/
private theorem trace_le_rank_of_contraction {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : (1-A).PosSemidef) :
    A.trace.re≤(A.rank:ℝ) := by
  classical
  let eigs := hA.isHermitian.eigenvalues
  have heigs_le_one (i : Fin d) : eigs i≤1 := by
    let x := ⇑(hA.isHermitian.eigenvectorBasis i)
    have hmul := hA.isHermitian.mulVec_eigenvectorBasis i
    have hnorm : (star x ⬝ᵥ x).re=1 := by
      change RCLike.re (star (WithLp.ofLp (hA.isHermitian.eigenvectorBasis i)) ⬝ᵥ
        WithLp.ofLp (hA.isHermitian.eigenvectorBasis i)) = 1
      rw [dotProduct_comm]
      simp only [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, algebraMap.coe_one, RCLike.one_re]
    have h := hB.re_dotProduct_nonneg x
    have hsub : (1-A)*ᵥx=x-(A*ᵥx) := by simp [Matrix.sub_mulVec]
    rw [hsub, dotProduct_sub] at h
    change 0 ≤ ((star x ⬝ᵥ x) - (star x ⬝ᵥ (A *ᵥ x))).re at h
    rw [Complex.sub_re] at h
    have hval : (star x ⬝ᵥ (A*ᵥx)).re=eigs i := by
      simpa [x,eigs] using (hA.isHermitian.eigenvalues_eq i).symm
    rw [hnorm,hval] at h
    linarith
  have hsum : (∑ i : Fin d, eigs i)≤∑ i : Fin d, if eigs i≠0 then (1:ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hz : eigs i=0
    · simp [hz]
    · simpa [hz] using heigs_le_one i
  have hcard : (∑ i : Fin d, if eigs i≠0 then (1:ℝ) else 0)=(A.rank:ℝ) := by
    rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
    change (∑ i : Fin d, if eigs i ≠ 0 then (1 : ℝ) else 0) =
      (Fintype.card {i : Fin d // eigs i ≠ 0} : ℝ)
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum,Complex.ofReal_re]
  exact hsum.trans_eq hcard

private theorem trace_product_nonneg {d : ℕ}
    {Q A : Matrix (Fin d) (Fin d) ℂ} (hQ : Qᴴ=Q) (hQ2 : Q*Q=Q)
    (hA : A.PosSemidef) : 0≤(Q*A).trace.re := by
  have h := hA.conjTranspose_mul_mul_same Q
  rw [hQ] at h
  have ht : (Q*A*Q).trace=(Q*A).trace := by
    rw [Matrix.trace_mul_cycle,hQ2]
  have hnon := h.trace_nonneg
  rw [ht] at hnon
  exact (Complex.nonneg_iff.mp hnon).1

private theorem trace_product_le_projector_rank {d : ℕ}
    {Q A : Matrix (Fin d) (Fin d) ℂ} (hQ : Qᴴ=Q) (hQ2 : Q*Q=Q)
    (hA : (1-A).PosSemidef) : (Q*A).trace.re≤(Q.rank:ℝ) := by
  have h := trace_product_nonneg hQ hQ2 hA
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,
    trace_projector _ hQ2] at h
  linarith

/-- S3.02: compression onto the new directions of a translate. -/
theorem rank_gain_ge_trace (d : ℕ) (F R : Submodule ℂ (Fin d → ℂ))
    (Q P : Matrix (Fin d) (Fin d) ℂ)
    (hQ : IsRangeProjection Q F) (hP : IsRangeProjection P R) :
    (finrank ℂ ↥(F⊔R):ℝ)-(finrank ℂ F:ℝ)≥((1-Q)*P).trace.re := by
  classical
  let N := 1-Q
  have hN : Nᴴ=N := by simp [N,Matrix.conjTranspose_sub,hQ.1]
  have hN2 : N*N=N := complement_idem hQ.2.1
  have hPpos : P.PosSemidef := projector_psd hP.1 hP.2.1
  have hA : (N*P*N).PosSemidef := by
    simpa only [hN] using hPpos.conjTranspose_mul_mul_same N
  have hB : (1-N*P*N).PosSemidef := by
    have hsub := (complement_psd hP.1 hP.2.1).conjTranspose_mul_mul_same N
    rw [hN] at hsub
    have hsum := (projector_psd hQ.1 hQ.2.1).add hsub
    have heq : Q+N*(1-P)*N=1-N*P*N := by
      calc
        _ = Q+N*N-N*P*N := by noncomm_ring
        _ = _ := by rw [hN2]; dsimp [N]; abel
    simpa only [heq] using hsum
  have ht : (N*P*N).trace=(N*P).trace := by rw [Matrix.trace_mul_cycle,hN2]
  have hrank := trace_le_rank_of_contraction (N*P*N) hA hB
  rw [ht] at hrank
  have hr1 := Matrix.rank_mul_le_left (N*P) N
  let E := F⊔R
  let f : E →ₗ[ℂ] Fin d → ℂ := N.mulVecLin.comp E.subtype
  have hinc : LinearMap.range (N*P).mulVecLin≤LinearMap.range f := by
    intro v hv
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hv
    have hx : P.mulVecLin x∈E :=
      (show R ≤ E from le_sup_right) (hP.2.2 ▸ LinearMap.mem_range_self P.mulVecLin x)
    exact LinearMap.mem_range.mpr ⟨⟨P.mulVecLin x,hx⟩,by
      simp [f,Matrix.mulVecLin_mul]⟩
  have hFker : ∀ x : F, f ⟨x.1,(show F ≤ E from le_sup_left) x.2⟩=0 := by
    intro x
    have hx : x.1∈LinearMap.range Q.mulVecLin := hQ.2.2.symm ▸ x.2
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
    change N.mulVecLin x.1=0
    rw [← hy,← LinearMap.comp_apply,← Matrix.mulVecLin_mul]
    have hNQ : N*Q=0 := by dsimp [N]; rw [Matrix.sub_mul,Matrix.one_mul,hQ.2.1,sub_self]
    simp [hNQ]
  let g : F →ₗ[ℂ] LinearMap.ker f :=
    (Submodule.inclusion (show F≤E from le_sup_left)).codRestrict (LinearMap.ker f)
      (fun x=>LinearMap.mem_ker.mpr (hFker x))
  have hg : Function.Injective g := by
    intro x y heq
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker f => z.1.1) heq
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  have hker : finrank ℂ F≤finrank ℂ (LinearMap.ker f) := LinearMap.finrank_le_finrank_of_injective hg
  have hrg : (N*P).rank≤finrank ℂ (LinearMap.range f) := by
    exact Submodule.finrank_mono hinc
  have hnat : (N*P*N).rank+finrank ℂ F≤finrank ℂ E := by omega
  have hreal : ((N*P*N).rank:ℝ)+(finrank ℂ F:ℝ)≤finrank ℂ E := by exact_mod_cast hnat
  dsimp [E] at hreal
  change (finrank ℂ ↥(F⊔R):ℝ)-(finrank ℂ F:ℝ)≥(N*P).trace.re
  linarith only [hreal,hrank]

/-- S3.03: an average positive gain yields a new translate. -/
theorem exists_translate_gain_of_coverage
    (d : ℕ) (I : Type*) [Fintype I] [Nonempty I]
    (R : I → Submodule ℂ (Fin d → ℂ))
    (P : I → Matrix (Fin d) (Fin d) ℂ)
    (F H : Submodule ℂ (Fin d → ℂ)) (Q S : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ)
    (hP : ∀ i, IsRangeProjection (P i) (R i))
    (hQ : IsRangeProjection Q F) (hS : IsRangeProjection S H) (hμ : 0<μ)
    (hcov : (averageProjection P-μ • S).PosSemidef)
    (hFH : finrank ℂ F<finrank ℂ H) :
    ∃ i : I, μ*((finrank ℂ H:ℝ)-(finrank ℂ F:ℝ)) ≤
      (finrank ℂ ↥(F⊔R i):ℝ)-(finrank ℂ F:ℝ) ∧ ¬R i≤F := by
  classical
  let N := 1-Q
  have hN : Nᴴ=N := by simp [N,Matrix.conjTranspose_sub,hQ.1]
  have hN2 : N*N=N := complement_idem hQ.2.1
  have htrace := trace_product_nonneg hN hN2 hcov
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul] at htrace
  have hSH := trace_projector S hS.2.1
  have hQF := trace_projector Q hQ.2.1
  change S.trace.re=(finrank ℂ (LinearMap.range S.mulVecLin):ℝ) at hSH
  rw [hS.2.2] at hSH
  change Q.trace.re=(finrank ℂ (LinearMap.range Q.mulVecLin):ℝ) at hQF
  rw [hQ.2.2] at hQF
  have ht := trace_product_le_projector_rank hQ.1 hQ.2.1 (complement_psd hS.1 hS.2.1)
  have ht' : (Q*S).trace.re≤(finrank ℂ F:ℝ) := by
    change (Q*S).trace.re≤(finrank ℂ (LinearMap.range Q.mulVecLin):ℝ) at ht
    rwa [hQ.2.2] at ht
  have hNS : (finrank ℂ H:ℝ)-(finrank ℂ F:ℝ)≤(N*S).trace.re := by
    dsimp [N]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,hSH]
    linarith
  have hmean : μ*((finrank ℂ H:ℝ)-(finrank ℂ F:ℝ))≤
      (N*averageProjection P).trace.re := by
    have := mul_le_mul_of_nonneg_left hNS hμ.le
    linarith only [this,htrace]
  let a := μ*((finrank ℂ H:ℝ)-(finrank ℂ F:ℝ))
  have hapos : 0<a := mul_pos hμ (sub_pos.mpr (by exact_mod_cast hFH))
  have hcard : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have heq : (N*averageProjection P).trace.re =
      (∑ i,(N*P i).trace.re)/(Fintype.card I:ℝ) := by
    simp [averageProjection,Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,
      Matrix.trace_sum,Complex.re_sum,div_eq_mul_inv,mul_comm]
  rw [heq] at hmean
  have hex : ∃ i : I,a≤(N*P i).trace.re := by
    by_contra! h
    have hsum : (∑ i : I,(N*P i).trace.re)<∑ i : I,a :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>h i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
    have := (le_div_iff₀ hcard).mp hmean
    dsimp [a] at hsum
    nlinarith only [this,hsum]
  obtain ⟨i,hi⟩ := hex
  have hg := rank_gain_ge_trace d F (R i) Q (P i) hQ (hP i)
  have hgain := hi.trans hg
  refine ⟨i,hgain,?_⟩
  intro hsub
  rw [sup_eq_left.mpr hsub,sub_self] at hgain
  exact (not_le_of_gt hapos) hgain

end Zeta23Arithmetic.Research.Step4Compression.S3

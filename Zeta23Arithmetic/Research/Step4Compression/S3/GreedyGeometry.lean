import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionGeometry
import Zeta23Arithmetic.Research.Step4Compression.S3.GreedySelection
import Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCovolume

noncomputable section
open Real Matrix Module Finset
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

/-- Construct the projection onto each selected span from a genuine basis,
including dimension zero. No choice of an orthogonal projector is an
unproved extra hypothesis of the greedy theorem. -/
theorem exists_range_projection (d : ℕ) (F : Submodule ℂ (Fin d→ℂ)) :
    ∃ Q : Matrix (Fin d) (Fin d) ℂ, IsRangeProjection Q F := by
  classical
  let b := Module.finBasis ℂ F
  let Y : Matrix (Fin d) (Fin (finrank ℂ F)) ℂ := fun i l=>F.subtype (b l) i
  have hc : Y.col=F.subtype ∘ b := by
    funext j i
    rfl
  have hi : LinearIndependent ℂ Y.col := by
    rw [hc]
    exact b.linearIndependent.map' F.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hpd := Matrix.PosDef.conjTranspose_mul_self Y
    (Matrix.mulVec_injective_iff.mpr hi)
  letI : Invertible (Yᴴ*Y) := Classical.choice hpd.isUnit.nonempty_invertible
  have hg := S4Q.gram_block_schur_quotient_det d (finrank ℂ F) 0 Y
    (0 : Matrix (Fin d) (Fin 0) ℂ)
  have hspan : LinearMap.range Y.mulVecLin=F := by
    rw [Matrix.range_mulVecLin,hc,Set.range_comp,← Submodule.map_span,b.span_eq,
      Submodule.map_top,Submodule.range_subtype]
  dsimp only at hg
  exact ⟨_,hg.1,hg.2.1,hg.2.2.1.trans hspan⟩

private theorem spanRanges_insert {d : ℕ} {I : Type*} [DecidableEq I]
    (R : I→Submodule ℂ (Fin d→ℂ)) (i : I) (t : Finset I) :
    spanRanges R (insert i t)=spanRanges R t⊔R i := by
  unfold spanRanges
  rw [Finset.iSup_insert]
  exact sup_comm (R i) (⨆ j ∈ t, R j)

private theorem range_le_spanRanges {d : ℕ} {I : Type*}
    (R : I→Submodule ℂ (Fin d→ℂ)) (i : I) (t : Finset I) (hi : i∈t) :
    R i ≤ spanRanges R t := by
  exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)

private theorem dim_le_d (d : ℕ) (F : Submodule ℂ (Fin d→ℂ)) :
    finrank ℂ F ≤ d := by
  have h := Submodule.finrank_le F
  simpa using h

/-- Complete distinct-index selection from a finite PSD coverage certificate.
The stopping argument is geometric and uses no probabilistic sampling. -/
theorem greedy_orbit_coverage
    (d : ℕ) (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I]
    (R : I→Submodule ℂ (Fin d→ℂ)) (P : I→Matrix (Fin d) (Fin d) ℂ)
    (H : Submodule ℂ (Fin d→ℂ)) (S : Matrix (Fin d) (Fin d) ℂ)
    (μ r ε : ℝ)
    (hP : ∀ i,IsRangeProjection (P i) (R i)) (hS : IsRangeProjection S H)
    (hμ : 0<μ) (hμ1 : μ ≤ 1) (_hr : 0 ≤ r) (hε : 0<ε) (hε1 : ε<1)
    (hcov : (averageProjection P-μ • S).PosSemidef)
    (hH : (d:ℝ)-r ≤ finrank ℂ H) :
    ∃ t : Finset I,t.card ≤ Nat.ceil (log (1/ε)/μ) ∧
      (d:ℝ)-r-ε*d ≤ finrank ℂ (spanRanges R t) := by
  let q := Nat.ceil (log (1/ε)/μ)
  let rank (t : Finset I) := finrank ℂ (spanRanges R t)
  have hgain : ∀ t,rank t<finrank ℂ H → ∃ i∉t,
      μ*((finrank ℂ H:ℝ)-rank t) ≤ (rank (insert i t):ℝ)-rank t := by
    intro t ht
    obtain ⟨Q,hQ⟩ := exists_range_projection d (spanRanges R t)
    obtain ⟨i,hi,hnew⟩ := exists_translate_gain_of_coverage d I R P
      (spanRanges R t) H Q S μ hP hQ hS hμ hcov ht
    refine ⟨i,fun hit=>hnew (range_le_spanRanges R i t hit),?_⟩
    change μ*((finrank ℂ H:ℝ)-(finrank ℂ (spanRanges R t):ℝ)) ≤
      (finrank ℂ (spanRanges R (insert i t)):ℝ)-(finrank ℂ (spanRanges R t):ℝ)
    rw [spanRanges_insert R i t]
    exact hi
  obtain ⟨t,ht,hd⟩ := greedy_coverage_core I rank d (finrank ℂ H) q μ hμ hμ1
    (dim_le_d d H) (fun t=>dim_le_d d (spanRanges R t)) hgain
  have hq : log (1/ε)/μ ≤ (q:ℝ) := Nat.le_ceil _
  have hqμ : log (1/ε) ≤ (q:ℝ)*μ := (div_le_iff₀ hμ).mp hq
  have hbase : 1-μ ≤ exp (-μ) := by linarith [Real.add_one_le_exp (-μ)]
  have hp : (1-μ)^q ≤ ε := calc
    _ ≤ (exp (-μ))^q := pow_le_pow_left₀ (sub_nonneg.mpr hμ1) hbase _
    _ = exp (-(q:ℝ)*μ) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ exp (-log (1/ε)) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  have hdε := mul_le_mul_of_nonneg_left hp (show 0 ≤ (d:ℝ) by positivity)
  refine ⟨t,ht,?_⟩
  dsimp [rank] at hd
  nlinarith only [hd,hdε,hH]

/-- The ceiling and logarithm budget are paid explicitly. The positivity of
the covered spectral space forces μ ≤ 1, not an external extra assumption. -/
theorem enough_forms_of_spectral_coverage
    (d c : ℕ) (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I]
    (T : I→Matrix (Fin d) (Fin c) ℂ) (P : I→Matrix (Fin d) (Fin d) ℂ)
    (H : Submodule ℂ (Fin d→ℂ)) (S : Matrix (Fin d) (Fin d) ℂ) (b : ℝ)
    (hd : 0<d) (hc : 0<c) (hb : 1000 ≤ b)
    (hP : ∀ i,IsRangeProjection (P i) (LinearMap.range (T i).mulVecLin))
    (hS : IsRangeProjection S H)
    (hcov : (averageProjection P-((c:ℝ)/(4*d)) • S).PosSemidef)
    (hH : (1-2/b^2)*(d:ℝ) ≤ finrank ℂ H) :
    ∃ t : Finset I,(t.card:ℝ)*c ≤ 5*d*log (1+b^2) ∧
      (1-4/b^2)*(d:ℝ) ≤ finrank ℂ (spanRanges (fun i=>LinearMap.range (T i).mulVecLin) t) := by
  classical
  let μ : ℝ := (c:ℝ)/(4*d)
  let ε : ℝ := 2/b^2
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hc0 : 0<(c:ℝ) := by exact_mod_cast hc
  have hb0 : 0<b := by linarith
  have hμ : 0<μ := by dsimp [μ]; positivity
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε<1 := by
    dsimp [ε]
    apply (div_lt_iff₀ (sq_pos_of_pos hb0)).mpr
    nlinarith
  have hdim : 0<(finrank ℂ H:ℝ) :=
    (mul_pos (sub_pos.mpr hε1) hd0).trans_le hH
  have hcomp := (average_range_projection_psd_le_one d c I T P hP).2.2.1
  have hpos : (1-μ • S).PosSemidef := by
    convert hcomp.add hcov using 1
    dsimp [μ]
    abel
  have hcompress := hpos.conjTranspose_mul_mul_same S
  have heq : Sᴴ*(1-μ • S)*S=(1-μ) • S := by
    simp only [hS.1,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,
      Matrix.smul_mul,hS.2.1,sub_smul,one_smul]
  rw [heq] at hcompress
  have htrace : S.trace.re=(finrank ℂ H:ℝ) := by
    rw [trace_projector S hS.2.1]
    change (finrank ℂ (LinearMap.range S.mulVecLin):ℝ)=_
    rw [hS.2.2]
  have ht := (Complex.nonneg_iff.mp hcompress.trace_nonneg).1
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,htrace] at ht
  have hμ1 : μ ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge ht) (mul_neg_of_neg_of_pos (sub_neg.mpr h) hdim)
  have hr : 0 ≤ ε*(d:ℝ) := by positivity
  have hH' : (d:ℝ)-ε*d ≤ finrank ℂ H := by
    dsimp [ε]; nlinarith only [hH]
  obtain ⟨t,ht,hrank⟩ := greedy_orbit_coverage d I
    (fun i=>LinearMap.range (T i).mulVecLin) P H S μ (ε*d) ε
    hP hS hμ hμ1 hr hε hε1 hcov hH'
  have hceil : (t.card:ℝ)<log (1/ε)/μ+1 :=
    (show (t.card:ℝ) ≤ (Nat.ceil (log (1/ε)/μ):ℝ) by exact_mod_cast ht).trans_lt
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
        apply (le_div_iff₀ hε).mpr; linarith)) hμ.le))
  have hc4 : (c:ℝ) ≤ 4*d := by
    have hden : 0<4*(d:ℝ) := by positivity
    have hratio : (c:ℝ)/(4*(d:ℝ))≤1 := hμ1
    simpa only [one_mul] using (div_le_iff₀ hden).mp hratio
  have hl : log (1/ε) ≤ log (1+b^2) := by
    apply Real.log_le_log (by positivity)
    dsimp [ε]
    rw [one_div_div]
    nlinarith [sq_nonneg b]
  have hlog4 : 4 ≤ log (1+b^2) := by
    have he : exp 4=(exp 1)^4 := by rw [← Real.exp_nat_mul]; norm_num
    have hb' : (exp 1)^4 ≤ (3:ℝ)^4 :=
      pow_le_pow_left₀ (exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    have h : exp 4 ≤ 1+b^2 := by rw [he]; nlinarith
    simpa using Real.log_le_log (exp_pos _) h
  have hcceil := mul_le_mul_of_nonneg_right hceil.le hc0.le
  have hcost : (t.card:ℝ)*c ≤ 4*d*log (1/ε)+c := calc
    _ ≤ (log (1/ε)/μ+1)*(c:ℝ) := hcceil
    _ = _ := by
      change (log (1/ε)/((c:ℝ)/(4*(d:ℝ)))+1)*(c:ℝ)=_
      field_simp [hc0.ne',hd0.ne'] <;> ring_nf
  have hcost' : (t.card:ℝ)*c ≤ 5*d*log (1+b^2) := by
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(d:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog4 hd0.le
    nlinarith only [hcost,hc4,h1,h2]
  refine ⟨t,hcost',?_⟩
  dsimp [ε] at hrank
  calc
    _ = (d:ℝ)-(2/b^2)*d-(2/b^2)*d := by ring
    _ ≤ _ := hrank

end Zeta23Arithmetic.Research.Step4Compression.S3

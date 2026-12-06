import Zeta23Arithmetic.Research.Step4Compression.Continuation.M28CoverageDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M28SpectralScalar
import Zeta23Arithmetic.Research.Step4Compression.S3.BlockSpectrum
import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionGeometry

/-! M28 candidate spectral receipt adapters.  The actual mean-frame
trace lower bound, source coordinate join, and spectral basis must still
be supplied.  These receivers do not constitute a formal S3.10 proof. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters
open scoped Matrix ComplexOrder BigOperators
open scoped Fint
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- The actual orthogonal orbit average in its diagonal eigenbasis.
The low-trace input must be proved for the literal ramified ranges.
Use the existing diagonal-tail theorem at b²/7: its error is 98/b⁴,
which is smaller than the retained 103/b⁴ defect. -/
theorem m28_half_of_diagonal_trace (P : Parameters) (D : Data P)
    (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (T : D.G → Matrix (Fin D.rowDim) (Fin (finrank ℂ D.Column)) ℂ)
    (Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    («λ» : Fin D.rowDim → ℝ)
    (hd : 0<D.rowDim) (hc : 0<finrank ℂ D.Column) (hb : 1000≤D.b)
    (hR : ∀ i, LinearMap.range (T i).mulVecLin =
      (D.projectedPoincare i).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ)))
    (hQ : ∀ i, IsRangeProjection (Q i) (LinearMap.range (T i).mulVecLin))
    («hλ» : ∀ i, 0≤«λ» i)
    (hA : averageProjection Q = Matrix.diagonal (fun i => («λ» i : ℂ)))
    (htrace : let a := (finrank ℂ D.Column:ℝ)/D.rowDim
              let low := Finset.univ.filter (fun i => «λ» i<a/2)
              let t := (low.card:ℝ)
              let ε := (D.b^4)⁻¹
              a*(t-Real.sqrt (19*ε*D.rowDim*t)-(1001/1000:ℝ)*ε*D.rowDim) ≤
                ∑ i ∈ low, «λ» i) : StrongHalfCoverage D := by
  classical
  let a : ℝ := (finrank ℂ D.Column:ℝ)/D.rowDim
  let low : Finset (Fin D.rowDim) := Finset.univ.filter (fun i=>«λ» i<a/2)
  let t : ℝ := low.card
  let ε : ℝ := (D.b^4)⁻¹
  have hd0 : 0<(D.rowDim:ℝ) := by exact_mod_cast hd
  have hc0 : 0<(finrank ℂ D.Column:ℝ) := by exact_mod_cast hc
  have ha : 0<a := div_pos hc0 hd0
  have hhi : (∑ i ∈ low, «λ» i) ≤ a*(t/2) := calc
    _ ≤ ∑ i ∈ low, a/2 := Finset.sum_le_sum (fun i hi=>
      (Finset.mem_filter.mp hi).2.le)
    _ = _ := by simp [t] <;> ring
  change a*(t-Real.sqrt (19*ε*D.rowDim*t)-(1001/1000:ℝ)*ε*D.rowDim)≤∑ i ∈ low,«λ» i at htrace
  have htail := m28_half_tail_scalar a D.rowDim t ε _ ha hd0 (by positivity)
    (by positivity) htrace hhi
  have hb0 : 0<D.b := by linarith
  have hmu : a/2=(finrank ℂ D.Column:ℝ)/(2*D.rowDim) := by dsimp [a]; ring
  have h98 : 2*(D.rowDim:ℝ)/(D.b^2/7)^2=98*(D.rowDim:ℝ)/D.b^4 := by
    field_simp [hb0.ne'] <;> ring
  have hbound : t≤2*(D.rowDim:ℝ)/(D.b^2/7)^2 := by
    rw [h98]
    have hh : 81*ε*D.rowDim≤98*(D.rowDim:ℝ)/D.b^4 := by
      dsimp [ε]
      have heq : 81*(D.b^4)⁻¹*(D.rowDim:ℝ)=81*(D.rowDim:ℝ)/D.b^4 := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by gcongr <;> norm_num) (by positivity)
    exact htail.trans hh
  obtain ⟨H,S,hS,hcov,hH⟩ := coverage_of_diagonal_tail_count D.rowDim
    (averageProjection Q) «λ» (a/2) (D.b^2/7) (by positivity) «hλ» (hA.trans (by
      apply Matrix.ext
      intro i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij])) hbound
  have hdim : (1-103/D.b^4)*(D.rowDim:ℝ)≤finrank ℂ H := by
    have hratio : 2/(D.b^2/7)^2=98/D.b^4 := by field_simp [hb0.ne'] <;> ring
    rw [hratio] at hH
    have hsmall : (98:ℝ)/D.b^4≤103/D.b^4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) hd0.le).trans hH
  rw [hmu] at hcov
  exact ⟨e,T,Q,H,S,hd,hc,hb,hR,hQ,hS,hcov,hdim⟩

/-- Exact frozen direct spectral interface, with no change of ranges. -/
theorem m28_direct_of_half (P : Parameters) (D : Data P)
    (h : StrongHalfCoverage D) : SourceSpectralCoverage D := by
  obtain ⟨e,T,Q,H,S,hd,hc,hb,hR,hQ,hS,hcov,hH⟩ := h
  let μ : ℝ := (finrank ℂ D.Column:ℝ)/(4*D.rowDim)
  have hμ : 0≤μ := by dsimp [μ]; positivity
  have hSpos : S.PosSemidef := by
    simpa only [hS.1,hS.2.1] using Matrix.posSemidef_conjTranspose_mul_self S
  have hm : (finrank ℂ D.Column:ℝ)/(2*D.rowDim)=2*μ := by dsimp [μ]; ring
  rw [hm] at hcov
  have hp := hcov.add (hSpos.smul hμ)
  have heq : (averageProjection Q-(2*μ) • S)+μ • S=averageProjection Q-μ • S := by
    rw [two_mul,add_smul]; abel
  rw [heq] at hp
  have hb2 : (103:ℝ)≤2*D.b^2 := by nlinarith
  have hsmall : (103:ℝ)/D.b^4≤2/D.b^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb2 (sq_nonneg D.b)]
  exact ⟨e,T,Q,H,S,hd,hc,hb,hR,hQ,hS,hp,
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) (by positivity)).trans hH⟩

/-- Keep the strong defect for joint completion.  The upper bound on the
half-threshold follows from actual PSD contraction on the nonzero high space. -/
theorem m28_joint_coverage_of_half (P : Parameters) (D : Data P)
    (h : StrongHalfCoverage D) :
    SourceCoverage D ((finrank ℂ D.Column:ℝ)/(2*D.rowDim))
      (103*(D.rowDim:ℝ)/D.b^4) (1/D.b^4) ∧
    (finrank ℂ D.Column:ℝ)≤2*D.rowDim := by
  classical
  letI : DecidableEq (Fin D.rowDim) := instDecidableEqFin D.rowDim
  obtain ⟨e,T,Q,H,S,hd,hc,hb,hR,hQ,hS,hcov,hH⟩ := h
  let μ : ℝ := (finrank ℂ D.Column:ℝ)/(2*D.rowDim)
  have hd0 : 0<(D.rowDim:ℝ) := by exact_mod_cast hd
  have hc0 : 0<(finrank ℂ D.Column:ℝ) := by exact_mod_cast hc
  have hμ : 0<μ := by dsimp [μ]; positivity
  have hb0 : 0<D.b := by linarith
  have hb4 : (104:ℝ)≤D.b^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at h
    linarith
  have hfrac : (103:ℝ)/D.b^4<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hdim : 0<(finrank ℂ H:ℝ) := (mul_pos (sub_pos.mpr hfrac) hd0).trans_le hH
  have hcomp := (average_range_projection_psd_le_one D.rowDim (finrank ℂ D.Column)
    D.G T Q hQ).2.2.1
  change (averageProjection Q-μ • S).PosSemidef at hcov
  have hpos := hcomp.add hcov
  rw [sub_add_sub_cancel] at hpos
  have hcompress := hpos.conjTranspose_mul_mul_same S
  have heq : Sᴴ*(1-μ • S)*S=(1-μ) • S := by
    simp only [hS.1,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,
      Matrix.smul_mul,hS.2.1,sub_smul,one_smul]
  rw [heq] at hcompress
  have htrace : S.trace.re = (finrank ℂ H : ℝ) := by
    rw [trace_projector S hS.2.1]
    change (finrank ℂ (LinearMap.range S.mulVecLin) : ℝ) = _
    rw [hS.2.2]
  have ht := (Complex.nonneg_iff.mp hcompress.trace_nonneg).1
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,htrace] at ht
  have hμ1 : μ≤1 := by
    by_contra! hbad
    exact (not_lt_of_ge ht) (mul_neg_of_neg_of_pos (sub_neg.mpr hbad) hdim)
  have hc2 : (finrank ℂ D.Column:ℝ)≤2*D.rowDim := by
    change (finrank ℂ D.Column:ℝ)/(2*D.rowDim)≤1 at hμ1
    simpa only [one_mul] using (div_le_iff₀ (show 0<2*(D.rowDim:ℝ) by positivity)).mp hμ1
  have hε1 : (1:ℝ)/D.b^4<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hH' : (D.rowDim:ℝ)-103*(D.rowDim:ℝ)/D.b^4≤finrank ℂ H := by
    convert hH using 1 <;> ring
  refine ⟨⟨e,fun i=>LinearMap.range (T i).mulVecLin,Q,H,S,hR,hQ,hS,hμ,hμ1,
    by positivity,by positivity,hε1,hcov,hH'⟩,hc2⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation

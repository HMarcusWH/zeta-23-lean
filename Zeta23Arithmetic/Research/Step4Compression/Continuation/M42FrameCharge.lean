import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
M42: single-column-norm charge for the actual compressed normalized frame.
Supplemental Mathlib-only candidate. The trace compression method is adapted
from the retained Alpöge / Claude / Anthropic source,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0),
New/Heights/OneDeterminant. No spread or row-positive conclusion is used.
-/
noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {C W V ι κ : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [FiniteDimensional ℂ C] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fintype ι] [Fintype κ]

/-- The diagonal trace formula, explicitly tied to an orthonormal basis.
Keep the frame-charge core Mathlib-only for isolated compilation. -/
theorem m42_trace_basis (E : End ℂ C) (b : OrthonormalBasis ι ℂ C) :
    LinearMap.trace ℂ C E=∑ i,⟪b i,E (b i)⟫_ℂ := by
  exact LinearMap.trace_eq_sum_inner E b

/-- A trace on any finite orthonormal family is charged by the original
sum of column norms, not by an assumed operator-norm estimate. -/
theorem m42_orthonormal_diag_charge (E : End ℂ C) (b : OrthonormalBasis ι ℂ C)
    (u : κ → C) (hu : Orthonormal ℂ u) :
    ∑ j, (⟪u j,E (u j)⟫_ℂ).re ≤ ∑ i, ‖E (b i)‖ := by
  classical
  let F : Submodule ℂ C := span ℂ ((univ.image u : Finset C) : Set C)
  let q := OrthonormalBasis.span hu (univ : Finset κ)
  let A : C →ₗ[ℂ] F := F.orthogonalProjectionOnto.toLinearMap ∘ₗ E
  have h := congrArg Complex.re (trace_comp_comm' F.subtype A)
  have hleft : (trace ℂ C (F.subtype ∘ₗ A)).re =
      ∑ i, (⟪F.starProjection (b i), E (b i)⟫_ℂ).re := by
    rw [m42_trace_basis _ b]
    simp only [Complex.re_sum, LinearMap.comp_apply, A]
    apply Finset.sum_congr rfl
    intro i hi
    change (⟪b i,F.starProjection (E (b i))⟫_ℂ).re = _
    rw [F.inner_starProjection_left_eq_right]
  have hright : (trace ℂ F (A ∘ₗ F.subtype)).re =
      ∑ j, (⟪u j,E (u j)⟫_ℂ).re := by
    rw [m42_trace_basis _ q, Complex.re_sum]
    calc
      _ = ∑ j : (univ : Finset κ), (⟪u j, E (u j)⟫_ℂ).re := by
        apply Finset.sum_congr rfl
        intro j hj
        change (⟪q j, F.orthogonalProjectionOnto (E (q j : C))⟫_ℂ).re = _
        rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
        have hq : (q j : C) = u j := OrthonormalBasis.span_apply hu univ j
        rw [hq]
      _ = _ := by
        simpa using Finset.sum_coe_sort (univ : Finset κ) (fun j => (⟪u j, E (u j)⟫_ℂ).re)
  rw [hleft,hright] at h
  rw [h]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ ‖⟪F.starProjection (b i),E (b i)⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖F.starProjection (b i)‖*‖E (b i)‖ := norm_inner_le_norm _ _
    _ ≤ 1*‖E (b i)‖ := mul_le_mul_of_nonneg_right
      ((F.norm_starProjection_apply_le _).trans_eq (b.orthonormal.1 i)) (norm_nonneg _)
    _ = _ := one_mul _

/-- Real spectral pairing, with the complex norm square retained. -/
theorem m42_spectral_energy (T : End ℂ W) (hT : T.IsSymmetric) (x : W) :
    (⟪x,T x⟫_ℂ).re = ∑ i : Fin (finrank ℂ W),
      hT.eigenvalues rfl i * ‖⟪hT.eigenvectorBasis rfl i,x⟫_ℂ‖^2 := by
  classical
  let q := hT.eigenvectorBasis (n := finrank ℂ W) rfl
  rw [← q.sum_inner_mul_inner x (T x),Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : T (q i) = (hT.eigenvalues rfl i:ℂ) • q i := hT.apply_eigenvectorBasis rfl i
  rw [← hT (q i) x,he,inner_smul_left]
  simp only [Complex.conj_ofReal]
  rw [show ⟪x,q i⟫_ℂ*((hT.eigenvalues rfl i:ℂ)*⟪q i,x⟫_ℂ)=
      (hT.eigenvalues rfl i:ℂ)*(⟪x,q i⟫_ℂ*⟪q i,x⟫_ℂ) by ring]
  rw [Complex.re_ofReal_mul]
  have hnorm : (⟪x, q i⟫_ℂ * ⟪q i, x⟫_ℂ).re = ‖⟪q i, x⟫_ℂ‖ ^ 2 := by
    change RCLike.re (⟪x, q i⟫_ℂ * ⟪q i, x⟫_ℂ) = _
    rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm x (q i), pow_two]
  rw [hnorm]

/-- A finite collection of nonnegative weights of total at most one in
each eigenvector column spends positive spectral excess at most once. -/
private theorem m42_weighted_positive_excess (a : ι → ℝ) (w : ι → κ → ℝ)
    (hw : ∀ i j,0≤w i j) (hcol : ∀ i, ∑ j,w i j≤1) :
    (∑ j,∑ i,a i*w i j) ≤ (∑ j,∑ i,w i j) +
      ∑ i with 1 < a i, (a i - 1) := by
  classical
  calc
    _ = ∑ i,a i*(∑ j,w i j) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i,((∑ j,w i j)+if 1<a i then a i-1 else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : 1<a i
      · rw [if_pos h]
        have hp := mul_le_mul_of_nonneg_left (hcol i) (sub_nonneg.mpr h.le)
        nlinarith only [hp]
      · rw [if_neg h,add_zero]
        exact (mul_le_mul_of_nonneg_right (le_of_not_gt h)
          (Finset.sum_nonneg fun j _=>hw i j)).trans_eq (one_mul _)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      exact congrArg (· + ∑ i with 1 < a i, (a i - 1)) Finset.sum_comm

/-- Compressed frame excess on its actual range. Normalize adjoint
eigenvectors ONLY when their eigenvalue is > 1, so a singular frame or
an empty range causes no division by zero. No polar operator is needed. -/
theorem m42_projector_excess (A : C →ₗ[ℂ] V) (B : C →ₗ[ℂ] W)
    (hB : ∀ x, ‖B x‖≤‖A x‖) (b : OrthonormalBasis ι ℂ C)
    (z : κ → W) (hz : Orthonormal ℂ z) :
    ∑ j, ‖B.adjoint (z j)‖^2 ≤ ∑ j, ‖B.range.starProjection (z j)‖^2 +
      ∑ i, ‖(A.adjoint ∘ₗ A-1) (b i)‖ := by
  classical
  let R := B.range
  let S : C →ₗ[ℂ] R := B.rangeRestrict
  let T : End ℂ R := S ∘ₗ S.adjoint
  have hT : T.IsSymmetric := by
    simpa [T] using LinearMap.isSymmetric_adjoint_comp_self S.adjoint
  let f := hT.eigenvectorBasis (n := finrank ℂ R) rfl
  let a := hT.eigenvalues (n := finrank ℂ R) rfl
  let hi := (univ : Finset (Fin (finrank ℂ R))).filter (fun i=>1<a i)
  have hev (i) : T (f i) = (a i:ℂ) • f i := hT.apply_eigenvectorBasis rfl i
  let u (i : hi) : C := (((Real.sqrt (a i))⁻¹:ℝ):ℂ) • S.adjoint (f i)
  have hpos (i : hi) : 0<a i := lt_trans zero_lt_one (Finset.mem_filter.mp i.2).2
  have hinner (i j) : ⟪S.adjoint (f i),S.adjoint (f j)⟫_ℂ =
      (a j:ℂ)*⟪f i,f j⟫_ℂ := by
    rw [LinearMap.adjoint_inner_left]
    change ⟪f i,T (f j)⟫_ℂ = _
    rw [hev,inner_smul_right]
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi0 := Real.sqrt_pos.2 (hpos i)
    have hs := Real.sq_sqrt (hpos i).le
    have hconj : (starRingEnd ℂ) (((Real.sqrt (a i))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (a i))⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    simp only [u, inner_smul_left, inner_smul_right, hconj, hinner]
    rw [orthonormal_iff_ite.mp f.orthonormal]
    by_cases h : i=j
    · subst j
      have he : (Real.sqrt (a i))⁻¹ * ((Real.sqrt (a i))⁻¹ * a i) = 1 := by
        field_simp [hi0.ne'] <;> nlinarith only [hs]
      simpa only [if_true, mul_one, Complex.ofReal_mul, Complex.ofReal_one] using
        congrArg Complex.ofReal he
    · have h' : (i:Fin (finrank ℂ R))≠j := fun e=>h (Subtype.ext e)
      simp [h,h']
  have hmass (i : hi) : ‖B (u i)‖^2=a i := by
    have hp := Real.sqrt_pos.2 (hpos i)
    have hs := Real.sq_sqrt (hpos i).le
    have hSu : S (u i) = (Real.sqrt (a i):ℂ) • f i := by
      change S ((((Real.sqrt (a i))⁻¹:ℝ):ℂ) • S.adjoint (f i)) = _
      rw [map_smul,show S (S.adjoint (f i))=T (f i) by rfl,hev,smul_smul]
      congr 1
      norm_cast
      field_simp [hp.ne'] <;> nlinarith only [hs]
    change ‖S (u i)‖^2=a i
    rw [hSu,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,f.orthonormal.1,mul_one,hs]
  have hdiag (i : hi) : a i-1≤(⟪u i,(A.adjoint ∘ₗ A-1) (u i)⟫_ℂ).re := by
    have hn := pow_le_pow_left₀ (norm_nonneg (B (u i))) (hB (u i)) 2
    rw [hmass] at hn
    have hA : (⟪A (u i), A (u i)⟫_ℂ).re = ‖A (u i)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have hU : (⟪u i, u i⟫_ℂ).re = 1 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm.trans (by simp [hu.1])
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply,
      inner_sub_right, LinearMap.adjoint_inner_right, Complex.sub_re, hA, hU] using
        sub_le_sub_right hn 1
  have hcharge : (∑ i ∈ hi, (a i - 1)) ≤ ∑ i, ‖(A.adjoint ∘ₗ A - 1) (b i)‖ := by
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_le_sum (fun i _=>hdiag i)).trans
      (m42_orthonormal_diag_charge (A.adjoint ∘ₗ A-1) b u hu)
  let q (j : κ) := R.orthogonalProjectionOnto (z j)
  let w (i : Fin (finrank ℂ R)) (j : κ) := ‖⟪f i,q j⟫_ℂ‖^2
  have hco (j : κ) : S.adjoint (q j)=B.adjoint (z j) := by
    apply ext_inner_left ℂ
    intro x
    rw [LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right]
    exact inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  have hrow (j : κ) : ‖B.adjoint (z j)‖^2=∑ i,a i*w i j := by
    rw [← hco, norm_sq_eq_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right S.adjoint,
      LinearMap.adjoint_adjoint]
    exact m42_spectral_energy T hT (q j)
  have hbase (j : κ) : (∑ i,w i j)=‖R.starProjection (z j)‖^2 :=
    f.sum_sq_norm_inner_right (q j)
  have hcol (i : Fin (finrank ℂ R)) : ∑ j,w i j≤1 := by
    have h := hz.sum_inner_products_le (x := (f i : W)) (s := univ)
    have hnorm : ‖(f i : W)‖ = 1 := f.orthonormal.1 i
    simpa only [w, q, inner_orthogonalProjectionOnto_eq_of_mem_left,
      norm_inner_symm (f i : W), hnorm, one_pow] using h
  simp_rw [hrow]
  calc
    _ ≤ (∑ j, ∑ i, w i j) + ∑ i with 1 < a i, (a i - 1) :=
      m42_weighted_positive_excess a w (by intro i j; positivity) hcol
    _ ≤ _ := by
      simp_rw [hbase]
      exact add_le_add le_rfl hcharge

end Zeta23Arithmetic.Research.Step4Compression.Continuation

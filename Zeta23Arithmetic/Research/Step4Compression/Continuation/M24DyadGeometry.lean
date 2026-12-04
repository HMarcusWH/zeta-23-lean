/-
M24: centered dyad estimates in the original Petersson Hilbert space.
The dyadSum identity and the finite-dimensional preimage inequality are
retained from Alpöge / Claude / Anthropic, Apache-2.0, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. New candidate proof bodies;
not compiled, and not a qualification of the retained source primitives.
-/
import Zeta23Arithmetic.New.Heights.OneDeterminant

noncomputable section
open Module Classical Complex EuclideanSpace Finset Fintype InnerProductSpace
  LinearMap Submodule OrthonormalBasis Real
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The diagonal of the normalized Gram defect controls the total mass in
both directions. This is the only use of its sign in the two-charge route. -/
theorem m24_frame_total {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (P : EuclideanSpace ℂ ι →ₗ[ℂ] V) (ε : ℝ)
    (h : ∑ i, ‖(P.adjoint ∘ₗ P-1) (.single i 1)‖ ≤ ε) :
    (Fintype.card ι:ℝ)-ε ≤ ∑ i, ‖P (.single i 1)‖^2 ∧
    (∑ i, ‖P (.single i 1)‖^2) ≤ (Fintype.card ι:ℝ)+ε := by
  let A := P.adjoint ∘ₗ P-1
  have hdiag (i : ι) : |‖P (.single i 1)‖^2-1| ≤ ‖A (.single i 1)‖ := by
    let x : EuclideanSpace ℂ ι := .single i 1
    have hx : ‖x‖=1 := by simp [x]
    have he : (⟪x,A x⟫_ℂ).re=‖P x‖^2-1 := by
      simp [A, inner_sub_right, LinearMap.adjoint_inner_right,
        hx] <;> rw [← Complex.ofReal_pow, Complex.ofReal_re]
    change |‖P x‖^2-1|≤‖A x‖
    rw [← he]
    exact (Complex.abs_re_le_norm _).trans (by
      simpa only [hx,one_mul] using norm_inner_le_norm x (A x))
  have hup := Finset.sum_le_sum (fun i (_ : i∈univ) => (le_abs_self _).trans (hdiag i))
  have hlo := Finset.sum_le_sum (fun i (_ : i∈univ) => (neg_le_abs _).trans (hdiag i))
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hup hlo
  change (∑ i, ‖A (.single i 1)‖)≤ε at h
  constructor <;> linarith

/-- The dyad pairing with an actual subspace basis is its projection mass.
The source's dyadSum identity is used at the original Hilbert metric. -/
theorem m24_dyad_projection_mass {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (A : Submodule ℂ V) (v : ι → V) :
    (⟪dyadSum (stdOrthonormalBasis ℂ V) v,
      dyadSum (stdOrthonormalBasis ℂ V)
        (fun i => (stdOrthonormalBasis ℂ A i : V))⟫_ℂ).re =
      ∑ i, ‖A.orthogonalProjectionOnto (v i)‖^2 := by
  rw [inner_dyadSum]
  simp only [Complex.ofReal_re]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [inner_orthogonalProjectionOnto_eq_of_mem_left] using
    (stdOrthonormalBasis ℂ A).sum_sq_norm_inner_right (A.orthogonalProjectionOnto (v i))

/-- Dyad pairing of nested subspaces. No arbitrary coordinates, eigenbasis
of an orbit-average matrix, or lifted theta metric occur in this statement. -/
theorem m24_nested_dyads {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (F W : Submodule ℂ V) (h : F≤W) :
    (⟪dyadSum (stdOrthonormalBasis ℂ V)
        (fun i => (stdOrthonormalBasis ℂ F i : V)),
      dyadSum (stdOrthonormalBasis ℂ V)
        (fun i => (stdOrthonormalBasis ℂ W i : V))⟫_ℂ).re = finrank ℂ F := by
  rw [m24_dyad_projection_mass]
  have hfix (i : Fin (finrank ℂ F)) :
      W.orthogonalProjectionOnto (stdOrthonormalBasis ℂ F i : V)=
        ⟨(stdOrthonormalBasis ℂ F i : V),h (stdOrthonormalBasis ℂ F i).2⟩ :=
    W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,h (stdOrthonormalBasis ℂ F i).2⟩
  simp only [hfix]
  change (∑ i, ‖(stdOrthonormalBasis ℂ F) i‖ ^ 2) = _
  simp [(stdOrthonormalBasis ℂ F).orthonormal.1]

/-- Pure centered-vector estimate, to be instantiated with the actual
Poincare dyad mean and the two nested subspace dyads. -/
theorem m24_centered_missing_mass {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U W F : V) (c d f e : ℝ)
    (hc : 0<c) (hd : 0<d) (he : 0≤e) (hf : f≤d)
    (hW : ‖W‖^2=d) (hF : ‖F‖^2=f) (hWF : (⟪W,F⟫_ℂ).re=f)
    (hU : ‖U‖^2≤(1+9*e)*c^2/d)
    (hUW : (1-5*e)*c≤(⟪U,W⟫_ℂ).re) :
    (c/d)*(d-f-Real.sqrt (19*e*d*(d-f)))≤(⟪U,W-F⟫_ℂ).re := by
  let a := c/d
  have ha : 0<a := div_pos hc hd
  have hcenter : ‖U-a • W‖^2≤19*e*c^2/d := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [inner_smul_right_eq_smul, RCLike.smul_re, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha.le, mul_pow,hW]
    have hmul := mul_le_mul_of_nonneg_left hUW (show 0≤2*a by positivity)
    have heq : (1+9*e)*c^2/d-2*a*((1-5*e)*c)+a^2*d=19*e*c^2/d := by
      dsimp [a]
      field_simp [hd.ne'] <;> ring
    change ‖U‖ ^ 2 - 2 * (a * (⟪U,W⟫_ℂ).re) + a ^ 2 * d ≤ _
    nlinarith only [hU, hmul, heq]
  have hdiff : ‖W-F‖^2=d-f := by
    rw [norm_sub_sq (𝕜 := ℂ), hW, hF]
    change d - 2 * (⟪W,F⟫_ℂ).re + f = d - f
    rw [hWF]
    ring
  have hs : ‖U-a • W‖*‖W-F‖≤a*Real.sqrt (19*e*d*(d-f)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hdiff,Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hcenter (sub_nonneg.mpr hf)
    have heq : 19*e*c^2/d*(d-f)=a^2*(19*e*d*(d-f)) := by
      dsimp [a]
      field_simp [hd.ne'] <;> ring
    exact hmul.trans_eq heq
  have hnorm : (⟪W, W-F⟫_ℂ).re = d-f := by
    rw [inner_sub_right, Complex.sub_re, hWF]
    have hself : (⟪W,W⟫_ℂ).re = ‖W‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) W).symm
    rw [hself, hW]
  have hre : (⟪U-a • W, W-F⟫_ℂ).re = (⟪U,W-F⟫_ℂ).re - a * (d-f) := by
    simp only [inner_sub_left, inner_smul_left_eq_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul, hnorm]
  have hC := norm_inner_le_norm (𝕜 := ℂ) (U-a • W) (W-F)
  have hR := Complex.re_le_norm (-⟪U-a • W, W-F⟫_ℂ)
  rw [Complex.neg_re, norm_neg, hre] at hR
  change a * (d-f-Real.sqrt (19*e*d*(d-f))) ≤ _
  nlinarith only [hC,hR,hs]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

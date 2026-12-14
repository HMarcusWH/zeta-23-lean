import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42FrameCharge

/-! M47: a single negative Gram charge on the kernel of the compressed
frame. This finite-dimensional result only needs equality of the full
and rejected energies on that kernel. Adapted from
`PR333_M47_Actual_S3_Source_Joins_2026-12-02.zip`, SHA-256
`abc84d77bac5741f8289c3501e6d4db0f05f2b285c467c42460b405fdc45ab22`. -/
noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {C V W ι κ : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [FiniteDimensional ℂ C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Fintype ι] [Fintype κ]

/-- The mass of a linear map on any orthonormal family is at most its
mass on a full orthonormal basis. The adjoint handles rectangular maps. -/
theorem m47_family_mass_le (K : C →ₗ[ℂ] V) (b : OrthonormalBasis ι ℂ C)
    (u : κ → C) (hu : Orthonormal ℂ u) :
    ∑ j, ‖K (u j)‖^2 ≤ ∑ i, ‖K (b i)‖^2 := by
  classical
  let q := stdOrthonormalBasis ℂ V
  calc
    _ = ∑ j, ∑ k, ‖⟪q k,K (u j)⟫_ℂ‖^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (q.sum_sq_norm_inner_right _).symm
    _ = ∑ k, ∑ j, ‖⟪u j,K.adjoint (q k)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      rw [← LinearMap.adjoint_inner_left K, norm_inner_symm (K.adjoint (q k)) (u j)]
    _ ≤ ∑ k, ‖K.adjoint (q k)‖^2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact hu.sum_inner_products_le (x := K.adjoint (q k)) (s := univ)
    _ = ∑ k, ∑ i, ‖⟪b i,K.adjoint (q k)⟫_ℂ‖^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (b.sum_sq_norm_inner_right _).symm
    _ = ∑ i, ∑ k, ‖⟪q k,K (b i)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      rw [LinearMap.adjoint_inner_right K, norm_inner_symm (K (b i)) (q k)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact q.sum_sq_norm_inner_right _

/-- On ker B, the full frame energy equals the rejected energy K.
This covers zero rank without division, and needs neither B nor K to
be an orthogonal projector. -/
theorem m47_kernel_rank_bound (A K : C →ₗ[ℂ] V) (B : C →ₗ[ℂ] W)
    (b : OrthonormalBasis ι ℂ C)
    (hker : ∀ x ∈ B.ker, ‖A x‖^2 = ‖K x‖^2) :
    (finrank ℂ C : ℝ) - (∑ i, ‖(A.adjoint ∘ₗ A - 1) (b i)‖) -
      (∑ i, ‖K (b i)‖^2) ≤ (finrank ℂ B.range : ℝ) := by
  classical
  let q := stdOrthonormalBasis ℂ B.ker
  let u (j : Fin (finrank ℂ B.ker)) : C := q j
  have hu : Orthonormal ℂ u := q.orthonormal.comp_linearIsometry B.ker.subtypeₗᵢ
  let E : End ℂ C := A.adjoint ∘ₗ A - 1
  have hcharge := m42_orthonormal_diag_charge (-E) b u hu
  have hdiag (j : Fin (finrank ℂ B.ker)) :
      (⟪u j,(-E) (u j)⟫_ℂ).re = 1 - ‖A (u j)‖^2 := by
    have hA : (⟪A (u j), A (u j)⟫_ℂ).re = ‖A (u j)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have hU : (⟪u j, u j⟫_ℂ).re = 1 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm.trans (by simp [hu.1 j])
    simp only [E, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Module.End.one_apply, inner_neg_right, inner_sub_right, Complex.neg_re,
      Complex.sub_re, LinearMap.adjoint_inner_right, hA, hU]
    ring
  simp_rw [hdiag, LinearMap.neg_apply, norm_neg] at hcharge
  rw [Finset.sum_sub_distrib] at hcharge
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcharge
  have hmass := m47_family_mass_le K b u hu
  have he (j : Fin (finrank ℂ B.ker)) : ‖A (u j)‖^2 = ‖K (u j)‖^2 :=
    hker _ (q j).2
  simp_rw [he] at hcharge
  have hr : (finrank ℂ B.range : ℝ) + finrank ℂ B.ker = finrank ℂ C := by
    exact_mod_cast B.finrank_range_add_finrank_ker
  change (finrank ℂ C : ℝ) - (∑ i, ‖E (b i)‖) - _ ≤ _
  linarith only [hcharge, hmass, hr]

/-- Apply the kernel charge to complementary algebraic maps. No
self-adjointness, idempotency, or nonzero good space is assumed. -/
theorem m47_good_image_rank (A : C →ₗ[ℂ] V) (R : End ℂ V)
    (b : OrthonormalBasis ι ℂ C) :
    (finrank ℂ C : ℝ) - (∑ i, ‖(A.adjoint ∘ₗ A - 1) (b i)‖) -
      (∑ i, ‖(1-R) (A (b i))‖^2) ≤ (finrank ℂ (R ∘ₗ A).range : ℝ) := by
  have hker (x : C) (hx : x ∈ (R ∘ₗ A).ker) :
      ‖A x‖ ^ 2 = ‖((1 - R) ∘ₗ A) x‖ ^ 2 := by
    have hz : R (A x) = 0 := LinearMap.mem_ker.mp hx
    simp [hz]
  simpa only [LinearMap.comp_apply] using
    m47_kernel_rank_bound A ((1 - R) ∘ₗ A) (R ∘ₗ A) b hker

end Zeta23Arithmetic.Research.Step4Compression.Continuation

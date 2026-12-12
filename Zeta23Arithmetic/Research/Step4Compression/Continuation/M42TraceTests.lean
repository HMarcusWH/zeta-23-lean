import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic trace tests from the M42 retained-source archive
(SHA-256 53f664fe4f256c88bda8fbd47e5f4bcbe644ef7f706fed7c2271ecfe3bcad9f4).
The actual normalized trace and its dyad dependencies belong to the separate
retained-source stage. -/

noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real EuclideanSpace
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Parseval for a tested orthonormal family, not a basis of all rows. -/
theorem m42_projection_test_le_dim {κ : Type*} [Fintype κ]
    (K : Submodule ℂ V) (z : κ → V) (hz : Orthonormal ℂ z) :
    ∑ j,‖K.starProjection (z j)‖^2≤(finrank ℂ K:ℝ) := by
  let q := stdOrthonormalBasis ℂ K
  have h (j : κ) : ‖K.starProjection (z j)‖^2=∑ i,‖⟪(q i:V),z j⟫_ℂ‖^2 := by
    simpa only [starProjection_apply, norm_coe,inner_orthogonalProjectionOnto_eq_of_mem_left]
      using (q.sum_sq_norm_inner_right (K.orthogonalProjectionOnto (z j))).symm
  simp_rw [h]
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j, ‖⟪(q i : V), z j⟫_ℂ‖ ^ 2) ≤ ∑ i : Fin (finrank ℂ K), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hBessel := hz.sum_inner_products_le (x := (q i : V)) (s := univ)
      calc
        (∑ j, ‖⟪(q i : V), z j⟫_ℂ‖ ^ 2) = ∑ j, ‖⟪z j, (q i : V)⟫_ℂ‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_inner_symm]
        _ ≤ 1 := by simpa only [norm_coe, q.orthonormal.1, one_pow] using hBessel
    _ = _ := by simp

/-- Nested ranges: the lost test trace is at most the dimension difference,
not the size or operator norm of the ramifying map. -/
theorem m42_nested_test_charge {κ : Type*} [Fintype κ]
    (R L : Submodule ℂ V) (hLR : L≤R) (z : κ → V) (hz : Orthonormal ℂ z) :
    ∑ j,‖R.starProjection (z j)‖^2≤∑ j,‖L.starProjection (z j)‖^2+
      ((finrank ℂ R:ℝ)-finrank ℂ L) := by
  let K := Lᗮ⊓R
  have hs : L⊔K=R := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hLR
  have hd : (finrank ℂ L:ℝ)+finrank ℂ K=finrank ℂ R := by
    exact_mod_cast Submodule.finrank_add_inf_finrank_orthogonal hLR
  have hsplit (x : V) : R.starProjection x=L.starProjection x+K.starProjection x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact R.add_mem (hLR (L.starProjection_apply_mem x)) (K.starProjection_apply_mem x).2
    · intro w hw
      rw [←hs] at hw
      obtain ⟨l,hl,k,hk,rfl⟩ := Submodule.mem_sup.mp hw
      have hkL : ⟪K.starProjection x,l⟫_ℂ=0 :=
        inner_eq_zero_symm.mp ((K.starProjection_apply_mem x).1 l hl)
      have hLk : ⟪L.starProjection x,k⟫_ℂ=0 :=
        hk.1 _ (L.starProjection_apply_mem x)
      have hleft : ⟪x-(L.starProjection x+K.starProjection x),l⟫_ℂ=0 := by
        rw [inner_sub_left,inner_add_left,hkL,add_zero,←inner_sub_left]
        exact L.starProjection_inner_eq_zero x l hl
      have hright : ⟪x-(L.starProjection x+K.starProjection x),k⟫_ℂ=0 := by
        rw [inner_sub_left,inner_add_left,hLk,zero_add,←inner_sub_left]
        exact K.starProjection_inner_eq_zero x k hk
      rw [inner_add_right,hleft,hright,add_zero]

  have hp (x : V) : ‖R.starProjection x‖^2=‖L.starProjection x‖^2+‖K.starProjection x‖^2 := by
    rw [hsplit,norm_add_sq (𝕜 := ℂ)]
    have hz0 : ⟪L.starProjection x,K.starProjection x⟫_ℂ=0 :=
      (K.starProjection_apply_mem x).1 _ (L.starProjection_apply_mem x)
    rw [hz0]; simp
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  linarith only [m42_projection_test_le_dim K z hz,hd]

/-- The same centered dyad estimate as M28, tested against an arbitrary
actual orthonormal family. The ambient dyad need not be a square matrix. -/
theorem m42_centered_test (U A J : V) (c d t e : ℝ)
    (hc : 0<c) (hd : 0<d) (ht : 0≤t) (he : 0≤e)
    (hA : ‖A‖^2=d) (hJ : ‖J‖^2=t) (hAJ : (⟪A,J⟫_ℂ).re=t)
    (hU : ‖U‖^2≤(1+9*e)*c^2/d) (hUA : (1-5*e)*c≤(⟪U,A⟫_ℂ).re) :
    (c/d)*(t-Real.sqrt (19*e*d*t))≤(⟪U,J⟫_ℂ).re := by
  let a := c/d
  have ha : 0<a := div_pos hc hd
  have hcenter : ‖U-a • A‖^2≤19*e*c^2/d := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [inner_smul_right_eq_smul,RCLike.smul_re,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ha.le,mul_pow,hA]
    have hm := mul_le_mul_of_nonneg_left hUA (show 0≤2*a by positivity)
    have hident : (1+9*e)*c^2/d-2*a*((1-5*e)*c)+a^2*d=19*e*c^2/d := by
      dsimp [a]; field_simp [hd.ne'] <;> ring
    change ‖U‖ ^ 2 - 2 * (a * (⟪U, A⟫_ℂ).re) + a ^ 2 * d ≤ _
    nlinarith only [hU, hm, hident]
  have hs : ‖U-a • A‖*‖J‖≤a*Real.sqrt (19*e*d*t) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hJ,Real.sq_sqrt (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hcenter ht
    have heq : 19*e*c^2/d*t=a^2*(19*e*d*t) := by
      dsimp [a]; field_simp [hd.ne'] <;> ring
    rwa [heq] at hm
  have hC := norm_inner_le_norm (𝕜 := ℂ) (U - a • A) J
  have hre : (⟪U - a • A, J⟫_ℂ).re = (⟪U, J⟫_ℂ).re - a * t := by
    simp only [inner_sub_left, inner_smul_left_eq_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul, hAJ]
  have hR := Complex.re_le_norm (-⟪U - a • A, J⟫_ℂ)
  rw [Complex.neg_re, norm_neg, hre] at hR
  change a * (t - Real.sqrt (19 * e * d * t)) ≤ _
  nlinarith only [hC, hR, hs]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

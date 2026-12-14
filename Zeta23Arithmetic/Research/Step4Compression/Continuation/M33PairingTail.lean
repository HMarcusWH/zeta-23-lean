import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M33: finite-dimensional norm control from the literal scalar Rallis
HasSum. No infinite operator-valued series and no chosen adjoint required.
The actual coefficient tail still needs the adelic counting join. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped InnerProductSpace

/-- Remove the identity summand before applying the scalar HasSum norm
majorant. The coefficients can have arbitrary complex phase. -/
theorem m33_weighted_pairing_tail {J : Type*} [DecidableEq J]
    (j0 : J) (v k : J → ℂ) (scale F : ℂ) (δ u : ℝ)
    (hu : 0 ≤ u) (hk : ∀ j, ‖k j‖ ≤ u)
    (h : HasSum (fun j => scale * (v j * k j)) F)
    (htail : HasSum (fun j => if j = j0 then 0 else ‖v j‖) δ) :
    ‖F - scale * (v j0 * k j0)‖ ≤ ‖scale‖ * δ * u := by
  have hsingle := hasSum_ite_eq j0 (scale * (v j0 * k j0))
  have hd := h.sub hsingle
  have hm := (htail.mul_left ‖scale‖).mul_right u
  apply hd.norm_le_of_bounded hm
  intro j
  by_cases hj : j = j0
  · subst j; simp
  · simp only [hj, if_false, sub_zero, norm_mul]
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk j) (norm_nonneg (v j)))
      (norm_nonneg scale)
    simpa only [mul_assoc] using H

section Inner
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Test the bilinear error against the error vector itself. This avoids
an operator norm/dual norm theorem and works without completeness. -/
theorem m33_pairing_to_vector_bound (A : W →ₗ[ℂ] W) (c : ℂ) (e : ℝ)
    (he : 0 ≤ e)
    (h : ∀ x y, ‖⟪x,A y⟫_ℂ-c*⟪x,y⟫_ℂ‖ ≤ ‖c‖*e*‖x‖*‖y‖) :
    ∀ y, ‖A y-c • y‖ ≤ ‖c‖*e*‖y‖ := by
  intro y
  let z := A y-c • y
  have hz : ‖z‖^2 ≤ ‖c‖*e*‖z‖*‖y‖ := by
    have H := h z y
    have E : ⟪z,A y⟫_ℂ-c*⟪z,y⟫_ℂ = ⟪z,z⟫_ℂ := by
      dsimp [z] at ⊢
      rw [inner_sub_right,inner_smul_right]
    rw [E, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at H
    exact H
  change ‖z‖ ≤ ‖c‖*e*‖y‖
  by_cases h0 : ‖z‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    by_contra! hbad
    have H := mul_pos hp (sub_pos.mpr hbad)
    nlinarith only [hz,H]

/-- Normalize a nonzero scalar factor, retaining its absolute phase-free
relative norm bound. -/
theorem m33_normalized_factor (A : W →ₗ[ℂ] W) (c : ℂ) (e : ℝ)
    (hc : c ≠ 0) (h : ∀ y, ‖A y-c • y‖ ≤ ‖c‖*e*‖y‖) :
    ∀ y, ‖(c⁻¹ • A) y-y‖ ≤ e*‖y‖ := by
  intro y
  have heq : (c⁻¹ • A) y-y = c⁻¹ • (A y-c • y) := by
    simp [LinearMap.smul_apply,smul_sub,smul_smul,hc]
  rw [heq,norm_smul,norm_inv]
  calc
    _ ≤ ‖c‖⁻¹*(‖c‖*e*‖y‖) := mul_le_mul_of_nonneg_left (h y) (by positivity)
    _ = _ := by field_simp [norm_ne_zero_iff.mpr hc]
end Inner
end Zeta23Arithmetic.Research.Step4Compression.Continuation

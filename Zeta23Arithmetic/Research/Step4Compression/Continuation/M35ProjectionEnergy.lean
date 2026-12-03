import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M35: projection bounds transporting energy between finite-dimensional
Hilbert spaces. The source metric and target metric enter via explicit
lower and upper norm comparisons. -/
noncomputable section
open Module Finset Submodule
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The squared Cauchy price with the zero case kept. -/
theorem m35_cross_price (a b c u : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hu : 0≤u) (h : a^2≤b*c) (hv : c^2≤u*a^2) : a^2≤u*b^2 := by
  have hsq := pow_le_pow_left₀ (sq_nonneg a) h 2
  rw [mul_pow] at hsq
  have hpaid := hsq.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg b))
  by_cases hz : a=0
  · simpa [hz] using (mul_nonneg hu (sq_nonneg b))
  · have ha2 : 0<a^2 := sq_pos_of_ne_zero hz
    by_contra! hbad
    have H := mul_lt_mul_of_pos_right hbad ha2
    nlinarith only [H,hpaid]

section Hilbert
variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- Projection preserves the pairing against a vector in its range. -/
theorem m35_projection_pairing {F : Submodule ℂ W} (z x : W) (hx : x∈F) :
    ⟪z,x⟫_ℂ=⟪F.starProjection z,x⟫_ℂ := by
  have h := F.starProjection_inner_eq_zero z x hx
  rw [inner_sub_left] at h
  exact sub_eq_zero.mp h

/-- Upper norm bound of T implies the correct lower bound for the energy
of the projection onto the image subspace, even if T is not onto V. -/
theorem m35_projection_dual_upper (T : W →ₗ[ℂ] V) (u : ℝ) (hu : 0≤u)
    (hT : ∀ x : W, ‖T x‖^2≤u*‖x‖^2) (F : Submodule ℂ W) (y : V) :
    ‖F.starProjection (T.adjoint y)‖^2≤u*‖(F.map T).starProjection y‖^2 := by
  let p := F.starProjection (T.adjoint y)
  let q := (F.map T).starProjection y
  have hp : p∈F := F.starProjection_apply_mem _
  have hTp : T p∈F.map T := ⟨p,hp,rfl⟩
  have H : ⟪p,p⟫_ℂ=⟪q,T p⟫_ℂ := calc
    _ = ⟪T.adjoint y,p⟫_ℂ := (m35_projection_pairing _ _ hp).symm
    _ = ⟪y,T p⟫_ℂ := LinearMap.adjoint_inner_left T p y
    _ = _ := m35_projection_pairing _ _ hTp
  have hC : ‖p‖^2≤‖q‖*‖T p‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) q (T p)
    rw [← H, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at h
    exact h
  exact m35_cross_price ‖p‖ ‖q‖ ‖T p‖ u (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hu hC (hT p)

/-- Lower norm bound of T controls the projection onto the image of the
high space. Use the projected vector in the image and a genuine preimage;
this works on every target vector, not just those in the image. -/
theorem m35_projection_dual_lower (T : W →ₗ[ℂ] V) (l : ℝ) (hl : 0<l)
    (hT : ∀ x : W, l*‖x‖^2≤‖T x‖^2) (H : Submodule ℂ W) (y : V) :
    l*‖(H.map T).starProjection y‖^2≤‖H.starProjection (T.adjoint y)‖^2 := by
  let q := (H.map T).starProjection y
  let p := H.starProjection (T.adjoint y)
  obtain ⟨x,hx,hTx⟩ : ∃ x∈H,T x=q := (H.map T).starProjection_apply_mem y
  have hq : q∈H.map T := (H.map T).starProjection_apply_mem y
  have E : ⟪q,q⟫_ℂ=⟪p,x⟫_ℂ := calc
    _ = ⟪y,q⟫_ℂ := (m35_projection_pairing y q hq).symm
    _ = ⟪y,T x⟫_ℂ := by rw [hTx]
    _ = ⟪T.adjoint y,x⟫_ℂ := (LinearMap.adjoint_inner_left T x y).symm
    _ = _ := m35_projection_pairing _ _ hx
  have hC : ‖q‖^2≤‖p‖*‖x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) p x
    rw [← E, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at h
    exact h
  have hSq : ‖x‖^2≤l⁻¹*‖q‖^2 := by
    have hh := hT x
    rw [hTx] at hh
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hh)
  have hh := m35_cross_price ‖q‖ ‖p‖ ‖x‖ l⁻¹ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (inv_nonneg.mpr hl.le) hC hSq
  rw [←div_eq_inv_mul] at hh
  have hmul := (le_div_iff₀ hl).mp hh
  simpa only [mul_comm] using hmul

/-- The original Petersson receipt is expressed in its own norm. Transfer
it to the actual physical norm, with no choice of unrelated coordinates. -/
theorem m35_energy_transfer {I : Type*} [Fintype I] [Nonempty I]
    (T : W →ₗ[ℂ] V) (l u mu : ℝ) (hl : 0<l) (hu : 0<u) (hmu : 0≤mu)
    (R : I → Submodule ℂ W) (H : Submodule ℂ W)
    (hT : ∀ x : W,l*‖x‖^2≤‖T x‖^2 ∧ ‖T x‖^2≤u*‖x‖^2)
    (hR : ∀ z : W, mu*‖H.starProjection z‖^2≤
      (∑ i : I,‖(R i).starProjection z‖^2)/(Fintype.card I:ℝ)) :
    ∀ y : V, (mu*l/u)*‖(H.map T).starProjection y‖^2≤
      (∑ i : I,‖((R i).map T).starProjection y‖^2)/(Fintype.card I:ℝ) := by
  intro y
  have hc : 0<(Fintype.card I:ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (m35_projection_dual_lower T l hl (fun x=>(hT x).1) H y) hmu
  have h2 := hR (T.adjoint y)
  have h3 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    m35_projection_dual_upper T u hu.le (fun x=>(hT x).2) (R i) y)
  rw [← Finset.mul_sum] at h3
  have h4 := div_le_div_of_nonneg_right h3 hc.le
  have hh : mu*(l*‖(H.map T).starProjection y‖^2)≤
      u*((∑ i : I,‖((R i).map T).starProjection y‖^2)/(Fintype.card I:ℝ)) := by
    exact (h1.trans h2).trans (h4.trans_eq (by ring))
  have hdiv : (mu*(l*‖(H.map T).starProjection y‖^2))/u ≤
      (∑ i : I,‖((R i).map T).starProjection y‖^2)/(Fintype.card I:ℝ) :=
    (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using hh)
  calc
    _ = (mu*(l*‖(H.map T).starProjection y‖^2))/u := by ring
    _ ≤ _ := hdiv

end Hilbert
end Zeta23Arithmetic.Research.Step4Compression.Continuation

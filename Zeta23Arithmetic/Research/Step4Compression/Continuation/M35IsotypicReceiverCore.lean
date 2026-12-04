import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35BlockTrace
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35IsotypicReceiverDefs

/-! Finite support, strict-low dimension and the trace on a single copy. -/

noncomputable section
open Module Matrix Finset Submodule
open scoped InnerProductSpace Matrix BigOperators ComplexOrder

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3

/-- A coordinate support subspace, without using the sup norm on Pi space
as a replacement for the given Hilbert norm. -/
theorem m35_coordinate_support {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : ℕ) (coord : W ≃ₗ[ℂ] (Fin D → ℂ)) (v : Fin D → ℝ) (mu : ℝ) :
    ∃ L : Submodule ℂ W,
      finrank ℂ L=(Finset.univ.filter (fun j=>v j < mu)).card ∧
      ∀ x∈L,∀ j,¬v j < mu → coord x j=0 := by
  classical
  let I := {j : Fin D // v j < mu}
  let ext0 : (I → ℂ) →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun x j=>if h : v j < mu then x ⟨j,h⟩ else 0
      map_add' := by intro x y; ext j; by_cases h : v j < mu <;> simp [h]
      map_smul' := by intro c x; ext j; by_cases h : v j < mu <;> simp [h] }
  let T := coord.symm.toLinearMap.comp ext0
  have hT : Function.Injective T := by
    intro x y he
    have H : ext0 x=ext0 y := coord.symm.injective he
    ext j
    have h := congrFun H j.1
    simpa [ext0,j.2] using h
  refine ⟨T.range,?_,?_⟩
  · rw [←(LinearEquiv.ofInjective T hT).finrank_eq]
    simp [finrank_pi,I,Fintype.card_subtype]
  · intro x hx j hj
    obtain ⟨z,rfl⟩ := hx
    simp [T,ext0,hj]

/-- Count the strict-low coordinates from a high-space Rayleigh bound.
The high threshold is strictly greater than the low threshold, so a weak
inequality on the low support suffices. -/
theorem m35_diagonal_tail {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (D : ℕ) (coord : W ≃ₗ[ℂ] (Fin D → ℂ)) (hD : finrank ℂ W=D)
    (v : Fin D → ℝ) (f : W → ℝ) (H : Submodule ℂ W) (lo hi : ℝ) (hgap : lo<hi)
    (hnorm : ∀ x : W, ∑ j,‖coord x j‖^2=‖x‖^2)
    (hdiag : ∀ x : W,f x=∑ j,v j*‖coord x j‖^2)
    (hH : ∀ x∈H,hi*‖x‖^2≤f x) :
    (Finset.univ.filter (fun j=>v j<lo)).card + finrank ℂ H ≤ D := by
  obtain ⟨L,hL,hzero⟩ := m35_coordinate_support D coord v lo
  have hlo (x : W) (hx : x∈L) : f x≤lo*‖x‖^2 := by
    rw [hdiag,←hnorm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : v j<lo
    · exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
    · rw [hzero x hx j h]; simp
  have hd := m35_rayleigh_dimension H L f lo hi hgap hH hlo
  simpa only [hL,hD] using hd

/-- The mask trace yields the actual unnormalized partial trace in a
single copy; no off-block Schur scalar lemma is needed here. -/
theorem m35_copy_trace {G : Type*} [Group G] [Fintype G] {r D : ℕ}
    {d m : Fin r → ℕ} (e : (Σ b : Fin r,Fin (d b) × Fin (m b)) ≃ Fin D)
    (Q U : G → Matrix (Fin D) (Fin D) ℂ) (v : ∀ b,Fin (m b)→ℝ)
    (hcov : ∀ s,Q s=U s*Q 1*(U s)ᴴ)
    (hdiag : ∀ a b : (Σ c : Fin r,Fin (d c) × Fin (m c)),
      averageProjection Q (e a) (e b)=if a=b then (v a.1 a.2.2:ℂ) else 0)
    (b : Fin r) (i : Fin (m b))
    (hJ : ∀ s,(U s)ᴴ*m35CopyMask e b i*U s=m35CopyMask e b i) :
    ∑ w : Fin (d b),Q 1 (e ⟨b,(w,i)⟩) (e ⟨b,(w,i)⟩) = (d b:ℂ)*(v b i:ℂ) := by
  classical
  let J := m35CopyMask e b i
  have H := m35_invariant_trace Q U J hcov hJ
  dsimp [J,m35CopyMask] at H
  rw [m35_mask_trace,m35_mask_trace] at H
  have hinj : Function.Injective (fun w : Fin (d b)=>e ⟨b,(w,i)⟩) := by
    intro x y h
    have he := e.injective h
    cases he; rfl
  rw [Finset.sum_image hinj.injOn,Finset.sum_image hinj.injOn] at H
  simp only [hdiag,if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  exact H.symm

end Zeta23Arithmetic.Research.Step4Compression.Continuation

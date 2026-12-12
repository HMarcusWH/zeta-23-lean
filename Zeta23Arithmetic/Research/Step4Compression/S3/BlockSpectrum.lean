import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionGeometry

noncomputable section
open Matrix Module Finset
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

/-- Exact finite averaging in coordinates, prior to Schur orthogonality.
The matrix coefficient average is retained, not replaced by a dimension
bound. This isolates the remaining representation-theoretic step. -/
theorem orbit_average_entry_contraction
    (d : ℕ) (I : Type) [Fintype I] (U : I → Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    averageProjection (fun s => U s * P * (U s)ᴴ) i j =
      ∑ a : Fin d, ∑ b : Fin d,
        P a b * ((Fintype.card I : ℝ)⁻¹ •
          (∑ s : I, U s i a * star (U s j b))) := by
  classical
  let c : ℝ := (Fintype.card I:ℝ)⁻¹
  have he (s : I) : (U s * P * (U s)ᴴ) i j =
      ∑ a : Fin d, ∑ b : Fin d, P a b*(U s i a*star (U s j b)) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  change (c • ∑ s : I, U s * P * (U s)ᴴ) i j = _
  simp only [Matrix.smul_apply,Matrix.sum_apply,he]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.mul_sum,mul_smul_comm] <;> rfl

/-- In a verified diagonal eigenbasis, the good-coordinate projector
is constructed explicitly; its rank pays every coordinate, including
repeated irreducible eigenvalues. No selection of distinct eigenvalues. -/
theorem coverage_of_diagonal_tail_count
    (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) («λs» : Fin d → ℝ)
    (μ b : ℝ)
    (hμ : 0 ≤ μ) («hλ» : ∀ i, 0 ≤ «λs» i)
    (hA : A = Matrix.diagonal (fun i => («λs» i : ℂ)))
    (hbad : ((Finset.univ.filter (fun i : Fin d => «λs» i < μ)).card:ℝ) ≤ 2*(d:ℝ)/b^2) :
    ∃ (H : Submodule ℂ (Fin d → ℂ)) (S : Matrix (Fin d) (Fin d) ℂ),
      IsRangeProjection S H ∧ (A-μ • S).PosSemidef ∧
      (1-2/b^2)*(d:ℝ) ≤ finrank ℂ H := by
  classical
  let v : Fin d → ℂ := fun i=>if «λs» i < μ then 0 else 1
  let S := Matrix.diagonal v
  let H := LinearMap.range S.mulVecLin
  have hH : Sᴴ=S := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases hg : «λs» i<μ <;> simp [S,v,hg,Matrix.conjTranspose_apply]
    · simp [S,Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hI : S*S=S := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [S,Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hg : «λs» i<μ <;> simp [v,hg]
      · intro k hk hki
        simp [Matrix.diagonal_apply_ne _ hki,Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · simp
    · simp only [S,Matrix.mul_apply]
      apply Eq.trans (Finset.sum_eq_zero (fun k hk=>?_)) (by simp [Matrix.diagonal_apply_ne _ h])
      by_cases hik : i=k
      · subst k
        simp [Matrix.diagonal_apply_ne _ h]
      · simp [Matrix.diagonal_apply_ne _ hik]
  have hcov : (A-μ • S).PosSemidef := by
    rw [hA,show S=Matrix.diagonal v by rfl,←Matrix.diagonal_smul,Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ («λs» i:ℂ)-μ • v i
    by_cases hg : «λs» i<μ
    · simpa [v,hg,Complex.nonneg_iff] using «hλ» i
    · have hgood : μ ≤ «λs» i := le_of_not_gt hg
      exact Complex.nonneg_iff.mpr ⟨by simpa [v,hg,Complex.smul_re,smul_eq_mul] using sub_nonneg.mpr hgood,
        by simp [v,hg,Complex.smul_im,smul_eq_mul]⟩
  have ht := trace_projector S hI
  change S.trace.re=(finrank ℂ H:ℝ) at ht
  have hcount : S.trace.re =
      ((Finset.univ.filter (fun i : Fin d=>¬ «λs» i<μ)).card:ℝ) := by
    rw [show S=Matrix.diagonal v by rfl,Matrix.trace_diagonal,Complex.re_sum]
    calc
      (∑ i : Fin d, (v i).re) = ∑ i : Fin d, if ¬ «λs» i<μ then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : «λs» i<μ <;> simp [v,h]
      _ = _ := Finset.sum_boole _ _
  have hpart := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin d))) (fun i=>«λs» i<μ)
  have hpart' : ((Finset.univ.filter (fun i : Fin d=>«λs» i<μ)).card:ℝ)+
      ((Finset.univ.filter (fun i : Fin d=>¬«λs» i<μ)).card:ℝ)=d := by
    exact_mod_cast (by simpa using hpart)
  refine ⟨H,S,⟨hH,hI,rfl⟩,hcov,?_⟩
  rw [hcount] at ht
  calc
    _ = (d:ℝ)-2*(d:ℝ)/b^2 := by ring
    _ ≤ _ := by linarith only [ht,hpart',hbad]

end Zeta23Arithmetic.Research.Step4Compression.S3

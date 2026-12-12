import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! M35: trace in each invariant eigencopy and strict-low dimension.
This bypasses a second multiplicity diagonalization. The genuine physical
block realization is still an explicit witness; its assembly and the M28
Petersson receipt must be qualified. Candidate only, uncompiled. -/
noncomputable section
open Matrix Module Finset Submodule
open scoped InnerProductSpace Matrix BigOperators ComplexOrder
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3

/-- The trace of the average in an invariant summand equals the trace
of the single identity-range projection in that summand. -/
theorem m35_invariant_trace {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (Q U : G → Matrix (Fin d) (Fin d) ℂ) (J : Matrix (Fin d) (Fin d) ℂ)
    (hcov : ∀ s,Q s=U s*Q 1*(U s)ᴴ)
    (hJ : ∀ s,(U s)ᴴ*J*U s=J) :
    (J*averageProjection Q).trace=(J*Q 1).trace := by
  classical
  have hterm (s : G) : (J*Q s).trace=(J*Q 1).trace := by
    calc
      _ = ((J*U s*Q 1)*(U s)ᴴ).trace := by rw [hcov]; simp only [Matrix.mul_assoc]
      _ = ((U s)ᴴ*(J*U s*Q 1)).trace := Matrix.trace_mul_comm _ _
      _ = (((U s)ᴴ*J*U s)*Q 1).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ]
  unfold averageProjection
  rw [Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum]
  simp_rw [hterm]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.real_smul]
  have hc : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp [hc]

/-- Exact trace on a coordinate subset, including an empty subset. -/
theorem m35_mask_trace {d : ℕ} (I : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.diagonal (fun j => if j∈I then (1:ℂ) else 0)*A).trace = ∑ j∈I,A j j := by
  classical
  simp [Matrix.trace,Matrix.diagonal_mul,←Finset.sum_filter]

/-- A high and low Rayleigh subspace cannot meet if the thresholds are
strictly separated. Weak inequality on the low side is enough. -/
theorem m35_rayleigh_dimension {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (H L : Submodule ℂ W) (f : W → ℝ) (lo hi : ℝ) (hgap : lo<hi)
    (hH : ∀ x∈H,hi*‖x‖^2≤f x) (hL : ∀ x∈L,f x≤lo*‖x‖^2) :
    finrank ℂ L + finrank ℂ H ≤ finrank ℂ W := by
  have hbot : H⊓L=⊥ := by
    apply bot_unique
    intro x hx
    have Hx := (hH x hx.1).trans (hL x hx.2)
    by_contra hn
    have hpos : 0<‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by simpa using hn))
    exact (not_lt_of_ge Hx) (mul_lt_mul_of_pos_right hgap hpos)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq H L
  rw [hbot,finrank_bot,add_zero] at hd
  rw [add_comm,←hd]
  exact Submodule.finrank_le _

/-- Weighted multiplicity really counts every coordinate, not just distinct
spectral values. The finite equivalence uses the full repeated block labels. -/
theorem m35_repeated_count (r D : ℕ) (d m : Fin r → ℕ)
    (e : (Σ b : Fin r,Fin (d b) × Fin (m b)) ≃ Fin D)
    (theta : ∀ b,Fin (m b)→ℝ) (mu : ℝ) :
    ((Finset.univ.filter (fun j : Fin D => theta (e.symm j).1 (e.symm j).2.2 < mu)).card:ℝ)=
      ∑ b,(d b:ℝ)*(Finset.univ.filter (fun i : Fin (m b)=>theta b i < mu)).card := by
  classical
  let bad (b : Fin r) (i : Fin (m b)) : Prop := theta b i < mu
  let restrictLabels :
      {a : (Σ b : Fin r,Fin (d b) × Fin (m b)) // bad a.1 a.2.2} ≃
        (Σ b : Fin r,Fin (d b) × {i : Fin (m b) // bad b i}) :=
    { toFun := fun a => ⟨a.1.1, a.1.2.1, ⟨a.1.2.2, a.2⟩⟩
      invFun := fun a => ⟨⟨a.1, a.2.1, a.2.2.1⟩, a.2.2.2⟩
      left_inv := by rintro ⟨⟨b, v, i⟩, hi⟩; rfl
      right_inv := by rintro ⟨b, v, i, hi⟩; rfl }
  let E : {j : Fin D // bad (e.symm j).1 (e.symm j).2.2} ≃
      (Σ b : Fin r,Fin (d b) × {i : Fin (m b) // bad b i}) :=
    e.symm.subtypeEquivOfSubtype.trans restrictLabels
  have h := Fintype.card_congr E
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype] at h
  exact_mod_cast h

/-- The scalar threshold multiplication is positive and keeps equality
at the threshold out of the bad set. -/
theorem m35_threshold_equiv (c d dim theta : ℝ) (hd : 0<d) (h : 0<dim) :
    dim*theta<dim*c/(4*d) ↔ theta<c/(4*d) := by
  rw [show dim*c/(4*d)=dim*(c/(4*d)) by ring]
  exact mul_lt_mul_iff_right₀ h

/-- The M28 quartic defect pays the registered quadratic defect. -/
theorem m35_quartic_to_quadratic (b d : ℝ) (hb : 1000≤b) (hd : 0≤d) :
    81*d/b^4≤2*d/b^2 := by
  have hb0 : 0<b := by linarith
  have hb2 : (81:ℝ)≤2*b^2 := by nlinarith only [hb,sq_nonneg (b-1000)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H := mul_le_mul_of_nonneg_right hb2 (mul_nonneg hd (sq_nonneg b))
  nlinarith only [H]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

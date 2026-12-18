import Zeta23Arithmetic.Research.Step4Compression.Continuation.M54ActualPeriodSelfTest
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53EmptyCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25SchurPrice

/-! M54: the sharper actual generator receipt is carried on the literal
fixed prefix, including the empty complement. No new arithmetic supplier
is asserted. All proof bodies await stock elaboration. -/
noncomputable section
open Real Matrix Module Parameters Data LevelPlaces.LevelForm
open scoped Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
variable {P : Parameters}

abbrev m54Beta (D : Data P) : ℝ := D.x^99+3*D.x^200*D.b^2
abbrev m54Q (D : Data P) (k : ℕ) : ℝ := (k:ℝ)*m54Beta D
abbrev m54K (D : Data P) : ℝ := D.b^2*exp ((202/1000000000000:ℝ)*D.logB)

def M54SharpGenerators {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n y V δ) : Prop :=
    ∀ (i : Fin w.k) (σ : ℂ ≃+* ℂ) x,
      weylNormSq (σ ∘ (D.ι .one (w.generator i)).1 x) ≤ exp (3*D.x^200*D.b^2)

/-- The nonempty branch constructs its own sharp norm evidence; the zero
branch uses no period generators. -/
theorem m54_fixed_sharp_completion (D : Data P) (n : ℕ) (y : Fin n → D.rows)
    (V δ : ℝ) (hi : LinearIndependent ℂ y) (hn : n≤D.rowDim)
    (hI : D.IndexLe y δ) (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ≤exp V) :
    ∃ w : M49FixedCompletion D n y V δ, M54SharpGenerators w := by
  rcases lt_or_eq_of_le hn with h | h
  · exact m54_selected_period_completion_sharp D n y V δ hi h hI hy
  · obtain ⟨w,hk⟩ := m53_empty_fixed_completion D n y V δ hi h.symm hI hy
    refine ⟨w,?_⟩
    intro i
    exact Fin.elim0 (Fin.cast hk i)

variable {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}

/-- Actual normalized generators, not a separately selected orthogonal
complement, supply the per-row covolume estimates. -/
theorem m54_complement_norm (w : M49FixedCompletion D n y V δ)
    (hsharp : M54SharpGenerators w) :
    ∀ σ a, (D.Θ 1 (w.z a)).normSqAt σ ≤ exp (m54Beta D) := by
  intro σ a
  exact w.generator_eq a ▸ normSqAt_goodProjTranslate_le (hsharp a σ)

theorem m54_sharp_quotient_receipt (w : M49FixedCompletion D n y V δ)
    (hsharp : M54SharpGenerators w) :
    FullQuotientCompletion D n w.k y V δ (m54Q D w.k) (m49G D) :=
  ⟨w.z,w.θ,m49Gamma D w.period w.θ,w.e,m49Lattice D w.θ,
    m49_theta_injective w,w.independent,w.dim_eq,w.fit,(m49_vol_nonzero w).1,
    (m49_vol_nonzero w).2,D.heightLe_volume_ratio_sq w.fit,w.prefix_cov,
    m25_schur_price_of_complement_norms P D n w.k y w.z (m54Beta D)
      (m54_complement_norm w hsharp),m49_gamma_nonzero w,m49_gamma_height_donor w,w.sum_e,
    m49_pairing_integral w,m49_recombine w⟩

theorem m54_sharp_paired_lower (w : M49FixedCompletion D n y V δ)
    (hsharp : M54SharpGenerators w) :
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+(w.k:ℝ)*m54K D := by
  have hv : ∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ w.z)) σ ≤ exp (V+m54Q D w.k) := by
    intro σ
    rw [show D.Θ 1 ∘ (y ⊕ᵥ w.z)=(D.Θ 1 ∘ y) ⊕ᵥ (D.Θ 1 ∘ w.z) from (Sum.comp_elim ..)]
    exact covolumeSq_elim_le (m54_complement_norm w hsharp σ) (w.prefix_cov σ)
  have hf := S4Q.heightLe_volume_rows_of_quotient_receipt P D n w.k y w.z V (m54Q D w.k) δ (m49G D)
    w.θ (m49Gamma D w.period w.θ) w.e (m49Lattice D w.θ)
    (m49_theta_injective w) w.independent w.dim_eq hv
    (m49_gamma_nonzero w) (m49_gamma_height_donor w) w.sum_e (m49_pairing_integral w) (m49_recombine w)
  have hf' : HeightLe (V+2*δ+(m54Q D w.k+(w.k:ℝ)*m49G D))
      (fun ι=>D.𝔷 (w.θ ι)/D.𝔷 1) := by convert hf using 1 <;> ring
  have hl := S4.defect_priced_height_cancel D.rowDim D.mainHeight (D.logB*D.budget)
    V δ (m54Q D w.k+(w.k:ℝ)*m49G D) (fun ι=>D.𝔷 (w.θ ι)) (D.𝔷 (1:D.MFoldTwist))
    (m49_vol_nonzero w).1 (m49_vol_nonzero w).2 (D.heightLe_volume_ratio_sq w.fit) hf'
  have hp := mul_le_mul_of_nonneg_left (m54_actual_price D) (show 0≤(w.k:ℝ) by positivity)
  dsimp [m54K,m54Q,m54Beta] at *
  nlinarith only [hl,hp]

/-- One actual family supplies both quotient and lower comparison. This
is not the old exact-short supplier: the input prefix is still explicit. -/
theorem m54_fixed_nearquadratic (D : Data P) (n : ℕ) (y : Fin n → D.rows)
    (V δ : ℝ) (hi : LinearIndependent ℂ y) (hn : n≤D.rowDim)
    (hI : D.IndexLe y δ) (hy : ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V) :
    ∃ w : M49FixedCompletion D n y V δ, M54SharpGenerators w ∧
      FullQuotientCompletion D n w.k y V δ (m54Q D w.k) (m49G D) ∧
      (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+(w.k:ℝ)*m54K D := by
  obtain ⟨w,hw⟩ := m54_fixed_sharp_completion D n y V δ hi hn hI hy
  exact ⟨w,hw,m54_sharp_quotient_receipt w hw,m54_sharp_paired_lower w hw⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation

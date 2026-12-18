import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53ActualPeriodComplement
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53EmptyCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53PriceCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedCore

/-! M53: direct fixed-prefix handoff and a separate stronger-price receiver.
The latter explicitly requires the sharp generator norm (paper-level
source derivation in the report). Do not count it as an actual Lean join
until the normalized source tests have been elaborated. -/
noncomputable section
open Real Matrix Module Parameters Data LevelPlaces.LevelForm
open scoped Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- The selected prefix is literal, with arbitrary V (including a smaller
short-family price). Only the complement is chosen. -/
theorem m53_fixed_completion (D : Data P) (n : ℕ) (y : Fin n → D.rows)
    (V δ : ℝ) (hi : LinearIndependent ℂ y) (hn : n≤D.rowDim)
    (hI : D.IndexLe y δ) (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ≤exp V) :
    Nonempty (M49FixedCompletion D n y V δ) := by
  rcases lt_or_eq_of_le hn with h | h
  · exact m53_selected_period_completion D n y V δ hi h hI hy
  · obtain ⟨w,_⟩ := m53_empty_fixed_completion D n y V δ hi h.symm hI hy
    exact ⟨w⟩

/-- M48 compatibility: no PeriodGeneratorSpan premise and no second
short-family existential at this interface. The actual retained period
arithmetic is still present in the nonempty branch. -/
theorem m53_tagged_completion_of_prefix (D : Data P) (p : M48StrongPrefix D) :
    Nonempty (M49FixedCompletion D p.w.basis.n p.w.basis.y
      (m49PrefixV D p) (m49PrefixDelta D p)) := by
  have hn : p.w.basis.n≤D.rowDim := by
    rw [p.w.original_dim]
    exact Submodule.finrank_le _
  exact m53_fixed_completion D p.w.basis.n p.w.basis.y
    (m49PrefixV D p) (m49PrefixDelta D p) p.w.basis.row_independent hn p.w.index p.w.covolume

/-- The compatible 23/2 bound is inherited, not a new unconditional
arithmetic bound. The input must be an actual tagged short prefix. -/
theorem m53_remainder_of_tagged_prefix (D : Data P) (p : M48StrongPrefix D) :
    D.m*D.remainder≤(23/2:ℝ)*(D.logB*D.budget) := by
  obtain ⟨w⟩ := m53_tagged_completion_of_prefix D p
  exact m49_remainder_eleven_half D ⟨p,w⟩

/-- A new price for the exact same w, with its stronger generator norm
supplied explicitly. Neither θ nor the local recombination is reselected. -/
theorem m53_lower_of_sharp_generators (D : Data P) (n : ℕ) (y : Fin n → D.rows)
    (V δ : ℝ) (w : M49FixedCompletion D n y V δ)
    (hsharp : ∀ (i : Fin w.k) (σ : ℂ ≃+* ℂ) x,
      weylNormSq (σ ∘ (D.ι .one (w.generator i)).1 x)≤exp (3*D.x^200*D.b^2)) :
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤
      V+2*δ+(w.k:ℝ)*(D.x^99+3*D.x^200*D.b^2+m49G D) := by
  let β := D.x^99+3*D.x^200*D.b^2
  let Q := (w.k:ℝ)*β
  have hb : ∀ σ i, (D.Θ 1 (w.z i)).normSqAt σ ≤ exp β := by
    intro σ i
    exact w.generator_eq i ▸ normSqAt_goodProjTranslate_le (hsharp i σ)
  have hv : ∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ w.z)) σ ≤ exp (V+Q) := by
    intro σ
    rw [show D.Θ 1 ∘ (y ⊕ᵥ w.z)=(D.Θ 1 ∘ y) ⊕ᵥ (D.Θ 1 ∘ w.z) from (Sum.comp_elim ..)]
    exact covolumeSq_elim_le (hb σ) (w.prefix_cov σ)
  have hf := S4Q.heightLe_volume_rows_of_quotient_receipt P D n w.k y w.z V Q δ (m49G D)
    w.θ (m49Gamma D w.period w.θ) w.e (m49Lattice D w.θ)
    (m49_theta_injective w) w.independent w.dim_eq hv
    (m49_gamma_nonzero w) (m49_gamma_height_donor w) w.sum_e (m49_pairing_integral w) (m49_recombine w)
  have hf' : HeightLe (V+2*δ+(Q+(w.k:ℝ)*m49G D))
      (fun ι=>D.𝔷 (w.θ ι)/D.𝔷 1) := by convert hf using 1 <;> ring
  have hl := S4.defect_priced_height_cancel D.rowDim D.mainHeight (D.logB*D.budget)
    V δ (Q+(w.k:ℝ)*m49G D) (fun ι=>D.𝔷 (w.θ ι)) (D.𝔷 (1:D.MFoldTwist))
    (m49_vol_nonzero w).1 (m49_vol_nonzero w).2 (D.heightLe_volume_ratio_sq w.fit) hf'
  dsimp [Q,β] at hl
  nlinarith only [hl]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

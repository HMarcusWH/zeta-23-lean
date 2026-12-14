import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos

/-!
Literal-witness compatibility for S34.

The input is one actual `M49TaggedReceipt`; this module does not construct
M48 normalization or a common period.  In particular it is not an
independent supplier.  The short scale, row tags, completion, fitted family,
period ratio and local losses remain fixed in every conclusion below.

The direct defect and paired-height paths use the prefix's positive row
dimension in the reciprocal-height argument.  The defect path uses Fischer's
inequality and the eighth-price estimate; it does not call the Schur-price
theorem or the old reciprocal-height endpoint.

Retained geometric inputs originate in Alpöge / Claude / Anthropic,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23Arithmetic.Research.Step4Compression.S34

variable (P : Parameters)

/-- Direct full-Gram completion on the literal tagged family.  The stronger
eighth price is paid by the same `Q`, `g`, local losses and period ratio. -/
theorem joint_defect_completion_of_tagged_row_pos_eighth
    (D : Data P) (tag : M49TaggedReceipt D) :
    FullDefectCompletion D tag.prefix.w.basis.n tag.completion.k
      tag.prefix.w.basis.y (m49PrefixV D tag.prefix) (m49PrefixDelta D tag.prefix)
      (D.b^3/8) 0 := by
  let w := tag.completion
  exact ⟨w.z, w.θ, m49Gamma D w.period w.θ, w.e, m49Q D w.k, m49G D,
    m49Lattice D w.θ, m49_theta_injective w, w.independent, w.dim_eq, w.fit,
    (m49_vol_nonzero w).1, (m49_vol_nonzero w).2,
    Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit tag.prefix.d_pos,
    w.prefix_cov, m49_full_covolume w, by simpa using m49_price_eighth w,
    m49_gamma_nonzero w, m49_gamma_height_donor w, w.sum_e,
    m49_pairing_integral w, m49_recombine w⟩

/-- Cancel forward and reciprocal heights for the exact stored fitted
family.  Positivity comes from this prefix, before any scalar cancellation. -/
theorem joint_paired_lower_of_tagged_row_pos
    (D : Data P) (tag : M49TaggedReceipt D) :
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget)) ≤
      m49PrefixV D tag.prefix + 2*m49PrefixDelta D tag.prefix +
        m49Q D tag.completion.k + (tag.completion.k:ℝ)*m49G D := by
  let w := tag.completion
  have hf : HeightLe
      (m49PrefixV D tag.prefix + 2*m49PrefixDelta D tag.prefix +
        (m49Q D w.k + (w.k:ℝ)*m49G D))
      (fun ι => D.𝔷 (w.θ ι)/D.𝔷 1) := by
    convert m49_forward_height w using 1 <;> ring
  have h := Zeta23Arithmetic.Research.Step4Compression.S4.defect_priced_height_cancel
    D.rowDim D.mainHeight (D.logB*D.budget) (m49PrefixV D tag.prefix)
    (m49PrefixDelta D tag.prefix) (m49Q D w.k + (w.k:ℝ)*m49G D)
    (fun ι => D.𝔷 (w.θ ι)) (D.𝔷 (1:D.MFoldTwist))
    (m49_vol_nonzero w).1 (m49_vol_nonzero w).2
    (Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit tag.prefix.d_pos) hf
  simpa only [add_assoc] using h

/-- An unbundled source join: every height, determinant and integrality
statement names the same stored witnesses.  The two local matrices may
differ between the embeddings, as required by the original determinant
argument; their loss sequence, period ratio and selected rows do not.

This explicitly retains information erased by separately existential
`FullQuotientCompletion` and `FullDefectCompletion` conclusions. -/
theorem joint_short_completion_compatibility
    (D : Data P) (tag : M49TaggedReceipt D) :
    let p := tag.prefix
    let w := tag.completion
    let γ := m49Gamma D w.period w.θ
    0 < p.w.normalization.q ∧
    (∀ i, p.w.basis.y i = m48ScaledMap D p.w.normalization.q
      (p.w.basis.tag i).1 (p.w.basis.a (p.w.basis.tag i).2)) ∧
    (∀ i, p.w.basis.y i ∈ Set.image2
      (fun s φ => m48ScaledMap D p.w.normalization.q s φ)
      (p.w.basis.used : Set D.G) D.integralRamified) ∧
    0 < p.w.basis.n ∧
    Function.Injective (D.Θ 1) ∧
    LinearIndependent ℂ (p.w.basis.y ⊕ᵥ w.z) ∧
    D.rowDim = p.w.basis.n+w.k ∧
    D.IsFitFamily w.θ ∧
    D.IndexLe p.w.basis.y (m49PrefixDelta D p) ∧
    D.CostsSquares (2*D.m*D.m) (w.period ·) ∧
    D.𝔷 (1:D.MFoldTwist) ≠ 0 ∧
    (∀ ι, D.𝔷 (w.θ ι) ≠ 0) ∧
    HeightLe (2*D.rowDim*(2*(D.logB*D.budget)-D.mainHeight))
      (fun ι => D.𝔷 (1:D.MFoldTwist)^2 / D.𝔷 (w.θ ι)^2) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ p.w.basis.y) σ ≤ exp (m49PrefixV D p)) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ (p.w.basis.y ⊕ᵥ w.z)) σ ≤
      exp (m49PrefixV D p + m49Q D w.k)) ∧
    (∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (p.w.basis.y ⊕ᵥ w.z)) (fun _ => σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp (m49Q D w.k)) ∧
    (∀ ι, γ ι ≠ 0) ∧
    HeightLe (m49G D) (fun ι => (‖γ ι‖^2:)⁻¹) ∧
    (∀ U : Finset ℕ, ∑ l ∈ U, w.e l ≤ m49PrefixDelta D p) ∧
    (∀ ι j, ∀ x ∈ m49Lattice D w.θ ι (j.comp (starRingEnd ℂ)),
      ∀ v ∈ m49Lattice D w.θ ι j, ‖j ⟪x,v⟫_ℂ‖ ≤ 1) ∧
    (∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
      ∃ M : Matrix (Fin p.w.basis.n ⊕ Fin w.k) (Fin p.w.basis.n ⊕ Fin w.k) ℂ,
        exp (-w.e ι.1) * ‖j (γ ι)‖^w.k ≤ ‖j M.det‖ ∧
        ∀ i, ∑ l, M i l • D.Θ (w.θ ι) ((p.w.basis.y ⊕ᵥ w.z) l) ∈
          m49Lattice D w.θ ι j) ∧
    (∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
      let j' := j.comp (starRingEnd ℂ)
      ∃ M' M : Matrix (Fin p.w.basis.n ⊕ Fin w.k) (Fin p.w.basis.n ⊕ Fin w.k) ℂ,
        (∀ i, ∑ l, M' i l • D.Θ (w.θ ι) ((p.w.basis.y ⊕ᵥ w.z) l) ∈
          m49Lattice D w.θ ι j') ∧
        (∀ i, ∑ l, M i l • D.Θ (w.θ ι) ((p.w.basis.y ⊕ᵥ w.z) l) ∈
          m49Lattice D w.θ ι j) ∧
        exp (-2*w.e ι.1) * ‖j' (γ ι)‖^w.k * ‖j (γ ι)‖^w.k ≤
          ‖j' M'.det‖ * ‖j M.det‖) ∧
    HeightLe (m49PrefixV D p + 2*m49PrefixDelta D p +
      m49Q D w.k + (w.k:ℝ)*m49G D) (fun ι => D.𝔷 (w.θ ι)/D.𝔷 1) ∧
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget)) ≤
      m49PrefixV D p + 2*m49PrefixDelta D p + m49Q D w.k + (w.k:ℝ)*m49G D ∧
    m49Q D w.k + (w.k:ℝ)*m49G D ≤ (w.k:ℝ)*(D.b^3/8) := by
  dsimp only
  let p := tag.prefix
  let w := tag.completion
  exact ⟨p.w.normalization.q_pos, p.w.basis.row_eq, p.w.member_integral_image,
    p.n_pos, m49_theta_injective w, w.independent, w.dim_eq, w.fit, p.w.index,
    w.period_cost, (m49_vol_nonzero w).1, (m49_vol_nonzero w).2,
    Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit p.d_pos,
    w.prefix_cov, m49_full_covolume w, m49_schur_price w,
    m49_gamma_nonzero w, m49_gamma_height_donor w, w.sum_e,
    m49_pairing_integral w, m49_recombine w, m49_recombine_pair w, m49_forward_height w,
    joint_paired_lower_of_tagged_row_pos P D tag, m49_price_eighth w⟩

end Zeta23Arithmetic.Research.Step4Compression.S34

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightReceipts
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25SchurPrice

/-! Separate Schur branch on the very same fixed completion. Uncompiled. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}

/-- Separate quotient price. Cancels the actual nonzero prefix determinant
at that embedding; never divides by its uniform upper bound. -/
theorem m49_schur_price (w : M49FixedCompletion D n y V δ) :
    ∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ w.z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp (m49Q D w.k) :=
  m25_schur_price_of_complement_norms P D n w.k y w.z (m49Beta D) (m49_complement_norm w)

/-- Both frozen completion types project from one explicit w. -/
theorem m49_quotient_receipt (w : M49FixedCompletion D n y V δ) :
    FullQuotientCompletion D n w.k y V δ (m49Q D w.k) (m49G D) :=
  ⟨w.z,w.θ,m49Gamma D w.period w.θ,w.e,m49Lattice D w.θ,
    m49_theta_injective w,w.independent,w.dim_eq,w.fit,(m49_vol_nonzero w).1,
    (m49_vol_nonzero w).2,D.heightLe_volume_ratio_sq w.fit,w.prefix_cov,
    m49_schur_price w,m49_gamma_nonzero w,m49_gamma_height_donor w,w.sum_e,
    m49_pairing_integral w,m49_recombine w⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation

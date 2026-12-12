import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25ScalePrice
import Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualHeight
import Zeta23Arithmetic.Research.Step4Compression.S4.HeightCancellation

/-! Fixed witness projections. The direct full-Gram price does not use a
Schur inverse. The separate quotient branch keeps the original Schur
contract. All candidates uncompiled; actual arithmetic source retained. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}

/-- Fischer directly on the same prefix and appended source generators.
In particular the height/defect path need not depend on the Schur lemma. -/
theorem m49_full_covolume (w : M49FixedCompletion D n y V δ) :
    ∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ w.z)) σ ≤ exp (V+m49Q D w.k) := by
  intro σ
  rw [show D.Θ 1 ∘ (y ⊕ᵥ w.z) = (D.Θ 1 ∘ y) ⊕ᵥ (D.Θ 1 ∘ w.z) from (Sum.comp_elim ..)]
  exact covolumeSq_elim_le (m49_complement_norm w σ) (w.prefix_cov σ)

/-- Use the stronger M25 scale estimate literally. -/
theorem m49_price_eighth (w : M49FixedCompletion D n y V δ) :
    m49Q D w.k + (w.k:ℝ)*m49G D ≤ (w.k:ℝ)*(D.b^3/8) := by
  have h := mul_le_mul_of_nonneg_left (m25_data_generator_price P D) (show 0≤(w.k:ℝ) by positivity)
  dsimp [m49Q,m49Beta,m49G]
  nlinarith only [h]

theorem m49_price_quarter (w : M49FixedCompletion D n y V δ) :
    m49Q D w.k + (w.k:ℝ)*m49G D ≤ (w.k:ℝ)*(D.b^3/4) := by
  have hb : 0 < D.b := Data.HasLogBound.pos D
  exact (m49_price_eighth w).trans (mul_le_mul_of_nonneg_left
    (by linarith [show 0≤D.b^3 by positivity] : D.b^3/8≤D.b^3/4) (by positivity))

theorem m49_theta_injective (w : M49FixedCompletion D n y V δ) : Function.Injective (D.Θ 1) :=
  (D.iotaAtLevel_injective 1).comp Subtype.val_injective

theorem m49_vol_nonzero (w : M49FixedCompletion D n y V δ) :
    D.𝔷 (1:D.MFoldTwist) ≠ 0 ∧ ∀ ι, D.𝔷 (w.θ ι) ≠ 0 := by
  have h (ϑ : D.MFoldTwist) : D.𝔷 ϑ ≠ 0 := by
    have hu : Function.Injective (D.Θ ϑ) :=
      (D.iotaAtLevel_injective ϑ).comp Subtype.val_injective
    have hk : LinearMap.ker (D.Θ ϑ) = ⊥ := LinearMap.ker_eq_bot.mpr hu
    simp [Data.𝔷, normDet_eq_zero_iff_ker_ne_bot, hk]
  exact ⟨h 1,fun ι=>h (w.θ ι)⟩

/-- The exact same complement supplies the full-defect price directly,
with K=b^3/8 and no Schur dependency in this proof body. -/
theorem m49_defect_receipt (w : M49FixedCompletion D n y V δ) :
    FullDefectCompletion D n w.k y V δ (D.b^3/8) 0 :=
  ⟨w.z,w.θ,m49Gamma D w.period w.θ,w.e,m49Q D w.k,m49G D,m49Lattice D w.θ,
    m49_theta_injective w,w.independent,w.dim_eq,w.fit,(m49_vol_nonzero w).1,
    (m49_vol_nonzero w).2,D.heightLe_volume_ratio_sq w.fit,w.prefix_cov,
    m49_full_covolume w,by simpa using m49_price_eighth w,
    m49_gamma_nonzero w,m49_gamma_height_donor w,w.sum_e,m49_pairing_integral w,m49_recombine w⟩

/-- Retain the exact θ in the conclusion instead of hiding it in a second
existential height receipt. This height receiver calls the retained
one_determinant via ActualHeight, with the direct Fischer covolume. -/
theorem m49_forward_height (w : M49FixedCompletion D n y V δ) :
    HeightLe (V+2*δ+m49Q D w.k+(w.k:ℝ)*m49G D)
      (fun ι=>D.𝔷 (w.θ ι)/D.𝔷 1) :=
  S4Q.heightLe_volume_rows_of_quotient_receipt P D n w.k y w.z V (m49Q D w.k) δ (m49G D)
    w.θ (m49Gamma D w.period w.θ) w.e (m49Lattice D w.θ)
    (m49_theta_injective w) w.independent w.dim_eq (m49_full_covolume w)
    (m49_gamma_nonzero w) (m49_gamma_height_donor w) w.sum_e (m49_pairing_integral w) (m49_recombine w)

/-- Paired heights cancel on that literal θ and the same nonzero volumes.
No fresh fitting family is chosen after computing the forward price. -/
theorem m49_paired_lower (w : M49FixedCompletion D n y V δ) :
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget)) ≤
      V+2*δ+m49Q D w.k+(w.k:ℝ)*m49G D := by
  have hf : HeightLe (V+2*δ+(m49Q D w.k+(w.k:ℝ)*m49G D))
      (fun ι=>D.𝔷 (w.θ ι)/D.𝔷 1) := by
    convert m49_forward_height w using 1 <;> ring
  have h := S4.defect_priced_height_cancel D.rowDim D.mainHeight (D.logB*D.budget)
    V δ (m49Q D w.k+(w.k:ℝ)*m49G D) (fun ι=>D.𝔷 (w.θ ι))
    (D.𝔷 (1:D.MFoldTwist)) (m49_vol_nonzero w).1 (m49_vol_nonzero w).2
    (D.heightLe_volume_ratio_sq w.fit) hf
  linarith only [h]

end Zeta23Arithmetic.Research.Step4Compression.Continuation

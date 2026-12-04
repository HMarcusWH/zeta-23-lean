/- PR #333 M15 actual source-matched certificate packaging, uncompiled.
The normalized Poincare F1--F4 estimates and their spectral theorem are
NOT established by this conditional adapter. -/
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCoverage

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters
open scoped Matrix ComplexOrder BigOperators Fint
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- A stronger actual direct certificate implies the registered weaker
spectral threshold, on the same row coordinates and range projectors. -/
theorem source_spectral_of_three_quarter
    (P : Parameters) (D : Data P)
    (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (T : D.G → Matrix (Fin D.rowDim) (Fin (finrank ℂ D.Column)) ℂ)
    (Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    (H : Submodule ℂ (Fin D.rowDim → ℂ))
    (S : Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    (hd : 0<D.rowDim) (hc : 0<finrank ℂ D.Column) (hb : 1000≤D.b)
    (hR : ∀ i, LinearMap.range (T i).mulVecLin =
      (D.projectedPoincare i).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ)))
    (hQ : ∀ i, IsRangeProjection (Q i) (LinearMap.range (T i).mulVecLin))
    (hS : IsRangeProjection S H)
    (hcov : (averageProjection Q -
      (3*(finrank ℂ D.Column:ℝ)/(4*D.rowDim)) • S).PosSemidef)
    (hH : (1-400/D.b^4)*(D.rowDim:ℝ) ≤ finrank ℂ H) :
    SourceSpectralCoverage D := by
  have hSpos : S.PosSemidef := by
    simpa only [hS.1,hS.2.1] using Matrix.posSemidef_conjTranspose_mul_self S
  let μ : ℝ := (finrank ℂ D.Column:ℝ)/(4*D.rowDim)
  have hμ : 0≤μ := by dsimp [μ]; positivity
  have h3 : 3*(finrank ℂ D.Column:ℝ)/(4*D.rowDim)=3*μ := by
    dsimp [μ]; ring
  rw [h3] at hcov
  have hsum := hcov.add (hSpos.smul (show 0≤2*μ by positivity))
  have heq : (averageProjection Q-(3*μ) • S)+(2*μ) • S =
      averageProjection Q-μ • S := by
    calc
      _ = averageProjection Q-((3*μ) • S-(2*μ) • S) := by abel
      _ = _ := by rw [← sub_smul]; congr 1; ring
  rw [heq] at hsum
  have hb0 : 0<D.b := by linarith
  have hb2 : (200:ℝ) ≤ D.b^2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 2
    norm_num at h
    linarith only [h]
  have hsmall : (400:ℝ)/D.b^4≤2/D.b^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (show (400:ℝ)≤2*D.b^2 by linarith) (sq_nonneg D.b)
    nlinarith only [h]
  have hH' : (1-2/D.b^2)*(D.rowDim:ℝ)≤finrank ℂ H :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) (by positivity)).trans hH
  exact ⟨e,T,Q,H,S,hd,hc,hb,hR,hQ,hS,hsum,hH'⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation

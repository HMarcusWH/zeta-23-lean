import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47CovarianceReceipt
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24SourceRankTransport
import Zeta23Arithmetic.Research.Step4Compression.S3.IsotypicSpectrum

/-! From the physical isotypic realization to coverage of the original ramified
Poincaré ranges. Both the projection and the repeated eigenvalues use the
coordinates of the same certificate. -/
noncomputable section
open Matrix Module Finset LinearMap
open scoped Matrix ComplexOrder BigOperators InnerProductSpace Fint
namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- The arithmetic group acts unitarily in the physical theta metric and moves
its identity projection onto each actual projected Poincaré range. -/
theorem data_projected_covariance {P : Parameters} (D : Data P) :
    ∃ (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
      (Q U : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
      (∀ x y : D.rows, (∑ i, star (e x i) * e y i) = ⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ) ∧
      (∀ s, IsRangeProjection (Q s) ((D.projectedPoincare s).range.map e.toLinearMap)) ∧
      U 1 = 1 ∧ (∀ s t, U (s*t) = U s * U t) ∧
      (∀ s, (U s)ᴴ * U s = 1 ∧ U s * (U s)ᴴ = 1) ∧
      ∀ s, Q s = U s * Q 1 * (U s)ᴴ := by
  exact D.m47_actual_covariance_candidate

/-- Keep the physical row coordinates fixed while presenting each actual range
by a matrix with precisely the number of source columns. -/
private theorem rectangular_range_in_coordinates {C W : Type*}
    [AddCommMonoid C] [Module ℂ C] [Module.Finite ℂ C] [AddCommMonoid W] [Module ℂ W]
    {n : ℕ} (e : W ≃ₗ[ℂ] (Fin n → ℂ)) (A : C →ₗ[ℂ] W) :
    ∃ T : Matrix (Fin n) (Fin (finrank ℂ C)) ℂ,
      LinearMap.range T.mulVecLin = A.range.map e.toLinearMap := by
  classical
  letI : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℂ
  let p := (Module.finBasis ℂ C).equivFun
  let L := e.toLinearMap ∘ₗ A ∘ₗ p.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨A (p.symm v), ⟨p.symm v,rfl⟩, rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨p x, by simp [L]⟩

/-- Convert the multiplicity-sensitive tail into the spectral inequality in
exactly the coordinates used by the physical projection certificate. -/
theorem spectral_coverage_of_isotypic {P : Parameters} (D : Data P)
    (cert : SourceIsotypicCertificate D) : SourceSpectralCoverage D := by
  classical
  obtain ⟨e,Q,U,r,d,m,ι,lam,hd,hc,hb,hpos,_,hQ,_,_,_,_,htrace,hdiag,htail⟩ := cert
  have hpsd : (Q 1).PosSemidef := by
    simpa only [(hQ 1).1, (hQ 1).2.1] using Matrix.posSemidef_conjTranspose_mul_self (Q 1)
  have hlam (b : Fin r) (i : Fin (m b)) : 0 ≤ lam b i := by
    have h : (0 : ℂ) ≤ (lam b i : ℂ) := by
      rw [htrace b i]
      exact Finset.sum_nonneg fun _ _ => hpsd.diag_nonneg
    exact (Complex.nonneg_iff.mp h).1
  let μ : ℝ := (finrank ℂ D.Column : ℝ) / (4 * D.rowDim)
  have hcount : (∑ b, (d b : ℝ) * (Finset.univ.filter
      (fun i : Fin (m b) => lam b i < (d b : ℝ) * μ)).card) ≤ 2*(D.rowDim:ℝ)/D.b^2 := by
    simpa only [μ, mul_div_assoc] using htail
  obtain ⟨H,S,hS,hcov,hH⟩ := coverage_of_block_tail_count D.rowDim r d m ι
    (averageProjection Q) lam μ D.b hpos (by dsimp [μ]; positivity) hlam
    (fun a b => by by_cases hab : a = b <;> simpa [hab] using hdiag a b) hcount
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  let A (s : D.G) : ↥D.Column →ₗ[ℂ] ↥D.rows :=
    D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.ramifyingOp .univ
  choose T hT using fun s => rectangular_range_in_coordinates
    (C := ↥D.Column) (W := ↥D.rows) e (A s)
  have hR (s : D.G) : LinearMap.range (T s).mulVecLin =
      (D.projectedPoincare s).range.map e.toLinearMap := by
    rw [m24_actual_ramified_range D s]
    exact hT s
  refine ⟨e,T,Q,H,S,hd,hc,hb,hR,?_,hS,hcov,hH⟩
  intro s
  rw [hR s]
  exact hQ s

end Zeta23Arithmetic.Research.Step4Compression.S3

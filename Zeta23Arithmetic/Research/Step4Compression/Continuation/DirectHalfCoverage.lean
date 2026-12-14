import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47DirectSpectral
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M28CoverageDefinitions

/-! Transport the actual M42 half-threshold and quartic defect into the
M28 matrix interface. The column coordinate basis need not be isometric.
Only the row coordinates use the Petersson orthonormal basis. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap OrthonormalBasis Real
open scoped InnerProductSpace Matrix BigOperators ComplexOrder Fint
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3

private theorem half_coordinate_receipt
    {V X J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup X] [Module ℂ X]
    [Fintype J] [Nonempty J]
    (W₀ : Submodule ℂ V) (C₀ : Submodule ℂ X)
    (R : J → Submodule ℂ W₀) (A : J → (↥C₀ →ₗ[ℂ] ↥W₀))
    (hrange : ∀ s, (A s).range = R s) (b₀ : ℝ)
    (half : 0 < finrank ℂ W₀ ∧ 0 < finrank ℂ C₀ ∧ 1000 ≤ b₀ ∧
      ∃ H : Submodule ℂ W₀, (1 - 80 / b₀^4) * (finrank ℂ W₀ : ℝ) ≤ finrank ℂ H ∧
        ∀ x : W₀, ((finrank ℂ C₀ : ℝ)/(2*finrank ℂ W₀))*‖H.starProjection x‖^2 ≤
          (∑ s : J,‖(R s).starProjection x‖^2)/(Fintype.card J:ℝ)) :
    ∃ (e : W₀ ≃ₗ[ℂ] (Fin (finrank ℂ W₀) → ℂ))
      (T : J → Matrix (Fin (finrank ℂ W₀)) (Fin (finrank ℂ C₀)) ℂ)
      (Q : J → Matrix (Fin (finrank ℂ W₀)) (Fin (finrank ℂ W₀)) ℂ)
      (H : Submodule ℂ (Fin (finrank ℂ W₀) → ℂ))
      (S : Matrix (Fin (finrank ℂ W₀)) (Fin (finrank ℂ W₀)) ℂ),
      0 < finrank ℂ W₀ ∧ 0 < finrank ℂ C₀ ∧ 1000 ≤ b₀ ∧
      (∀ s, LinearMap.range (T s).mulVecLin = (R s).map e.toLinearMap) ∧
      (∀ s, IsRangeProjection (Q s) (LinearMap.range (T s).mulVecLin)) ∧
      IsRangeProjection S H ∧
      (averageProjection Q - ((finrank ℂ C₀:ℝ)/(2*finrank ℂ W₀)) • S).PosSemidef ∧
      (1-103/b₀^4)*(finrank ℂ W₀:ℝ) ≤ finrank ℂ H := by
  obtain ⟨hd,hc,hb,H,hH,hE⟩ := half
  letI : FiniteDimensional ℂ (↥C₀) := FiniteDimensional.of_finrank_pos hc
  let b := stdOrthonormalBasis ℂ (↥W₀)
  let p := Module.finBasis ℂ (↥C₀)
  let T (s : J) := (A s).toMatrix p b.toBasis
  let Q (s : J) := m47Matrix b (R s).starProjection.toLinearMap
  let S := m47Matrix b H.starProjection.toLinearMap
  let μ : ℝ := (finrank ℂ C₀:ℝ)/(2*finrank ℂ W₀)
  have hR (s : J) : LinearMap.range (T s).mulVecLin=(R s).map (m47Coord b).toLinearMap := calc
    _ = (A s).range.map (m47Coord b).toLinearMap :=
      m47_rectangular_range b p (A s)
    _ = _ := congrArg (fun K : Submodule ℂ W₀ => K.map (m47Coord b).toLinearMap) (hrange s)
  have hQ (s : J) : IsRangeProjection (Q s) (LinearMap.range (T s).mulVecLin) := by
    rw [hR s]
    exact m47_matrix_projection b (R s)
  have hcov := m47_matrix_coverage b R H μ hE
  have hdim : finrank ℂ (H.map (m47Coord b).toLinearMap)=finrank ℂ H := by
    let f := (m47Coord b).toLinearMap.comp H.subtype
    have hi : Function.Injective f := (m47Coord b).injective.comp H.subtype_injective
    have hr : f.range=H.map (m47Coord b).toLinearMap := by simp [f,LinearMap.range_comp]
    exact (congrArg (fun K : Submodule ℂ (Fin (finrank ℂ W₀) → ℂ) => finrank ℂ ↥K)
      hr).symm.trans (LinearEquiv.ofInjective f hi).finrank_eq.symm
  have hsmall : (80:ℝ)/b₀^4 ≤ 103/b₀^4 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨m47Coord b,T,Q,H.map (m47Coord b).toLinearMap,S,hd,hc,hb,hR,hQ,
    m47_matrix_projection b H,hcov,?_⟩
  rw [hdim]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) (by positivity)).trans hH

/-- The joint budget accepts the M42 loss of 80 in its allowance of 103. -/
theorem directStrongHalfCoverage {P : Parameters} (D : Data P) : StrongHalfCoverage D := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  let A (s : D.G) : ↥D.Column →ₗ[ℂ] ↥D.rows :=
    D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.ramifyingOp .univ
  exact half_coordinate_receipt D.rows D.Column
    (fun s : D.G => (D.projectedPoincare s).range) A
    (fun s => (m24_actual_ramified_range D s).symm) D.b D.m42_actual_half80_candidate

end Zeta23Arithmetic.Research.Step4Compression.Continuation

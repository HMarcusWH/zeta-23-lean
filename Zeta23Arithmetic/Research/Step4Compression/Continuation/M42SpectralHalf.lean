import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42ActualTrace
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42SpectralTrace

/-! Actual row half-spectrum specialization from the M42 archive,
SHA-256 53f664fe4f256c88bda8fbd47e5f4bcbe644ef7f706fed7c2271ecfe3bcad9f4. The prior spectral module supplies the
same generic average and half-spectrum estimate. -/

noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real EuclideanSpace
open scoped InnerProductSpace BigOperators Fint
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

/-- Perform the spectral specialization before substituting the arithmetic
row space. All nested projection instances come from the same submodule. -/
private theorem m42_row_half80 {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Fintype I] [Nonempty I]
    (W : Submodule ℂ V) (R : I → Submodule ℂ W) (c : ℕ) (b : ℝ)
    (trace : 0 < finrank ℂ W ∧ 0 < c ∧ 1000 ≤ b ∧
      ∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
        ((c : ℝ) / finrank ℂ W) * ((n : ℝ) -
          Real.sqrt (19 * (b^4)⁻¹ * finrank ℂ W * n) -
          (1001/1000 : ℝ) * (b^4)⁻¹ * finrank ℂ W) ≤
        (∑ s : I, ∑ j, ‖(R s).starProjection (z j)‖^2) / (Fintype.card I : ℝ)) :
    0 < finrank ℂ W ∧ 0 < c ∧ 1000 ≤ b ∧
    ∃ H : Submodule ℂ W, (1 - 80 / b^4) * (finrank ℂ W : ℝ) ≤ finrank ℂ H ∧
      ∀ x : W, ((c : ℝ) / (2 * finrank ℂ W)) * ‖H.starProjection x‖^2 ≤
        (∑ s : I, ‖(R s).starProjection x‖^2) / (Fintype.card I : ℝ) := by
  obtain ⟨hd, hc, hb, htrace⟩ := trace
  obtain ⟨H, hH, hE⟩ :=
    m42_half_from_trace R c (b^4)⁻¹ (by exact_mod_cast hc) hd (by positivity) htrace
  exact ⟨hd, hc, hb, H, by simpa only [div_eq_mul_inv] using hH, hE⟩

/-- Exact stronger literal row receipt, isolated from the Rallis chain so
this proof can be compiled without first qualifying M32-M35. -/
lemma m42_actual_half80_candidate :
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    0<D.rowDim ∧ 0<finrank ℂ D.Column ∧ 1000≤D.b ∧
    ∃ H : Submodule ℂ D.rows,
      (1-80/D.b^4)*(D.rowDim:ℝ)≤finrank ℂ H ∧
      ∀ x : D.rows, ((finrank ℂ D.Column:ℝ)/(2*D.rowDim))*‖H.starProjection (𝕜 := ℂ) x‖^2≤
      (∑ s : D.G,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) x) (D.projectedPoincare s).range‖^2)/(Fintype.card D.G:ℝ) := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  exact m42_row_half80 D.rows (fun s : D.G => (D.projectedPoincare s).range)
    (finrank ℂ D.Column) D.b D.m42_actual_trace_candidate
end Data

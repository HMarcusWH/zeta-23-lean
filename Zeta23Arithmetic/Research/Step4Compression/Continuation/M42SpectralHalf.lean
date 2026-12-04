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
  obtain ⟨hd,hc,hb,htrace⟩ := D.m42_actual_trace_candidate
  have h := m42_half_from_trace (fun s : D.G=>(D.projectedPoincare s).range)
    (finrank ℂ D.Column:ℝ) (D.b^4)⁻¹ (by exact_mod_cast hc) hd (by positivity) htrace
  refine ⟨hd,hc,hb,?_⟩
  obtain ⟨H,hH,hE⟩ := h
  exact ⟨H,by simpa only [div_eq_mul_inv] using hH,hE⟩
end Data

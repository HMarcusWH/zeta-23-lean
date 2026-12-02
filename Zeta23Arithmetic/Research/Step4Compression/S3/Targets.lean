import Zeta23Arithmetic.New.Endgame.LongForms
import Zeta23Arithmetic.New.Filling.FillingTheorem
import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

/-! Actual old enough-forms statement and row positivity, without using the
old proofs. Both propositions are independent supplier targets. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Finset LinearMap Real Submodule Module Matrix Parameters
open scoped Matrix ComplexOrder BigOperators InnerProductSpace Fint
noncomputable section

def data_rowdim_pos_independent_target : Prop :=
  ∀ {P} (D : Data P), 0 < D.rowDim

def enough_forms_via_projected_coverage_direct_target : Prop :=
  ∀ {P} (D : Data P), 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
    ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.rowDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

/-- Direct source-matched spectral certificate. No covariance premise. -/
def data_projected_orbit_coverage_target : Prop :=
  ∀ (P : Parameters) (D : Data P), Zeta23Arithmetic.Research.Step4Compression.S34.SourceSpectralCoverage D

/-- The isotypic route must exhibit the actual group covariance, physical
metric and spectral block data. In this coordinate form the repeated block
eigenbasis diagonalizes the orbit average, and the eigenvalue price is
the unnormalized partial trace divided by the irreducible dimension. -/
def SourceIsotypicCertificate (D : Data P) : Prop :=
  ∃ (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (Q U : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ)
    (r : ℕ) (d m : Fin r → ℕ)
    (ι : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin D.rowDim)
    («λs» : ∀ b, Fin (m b) → ℝ),
    0<D.rowDim ∧ 0<finrank ℂ D.Column ∧ 1000 ≤ D.b ∧
    (∀ b, 0<d b) ∧
    (∀ x y : D.rows, (∑ i, star (e x i) * e y i) =
      ⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ) ∧
    (∀ s, IsRangeProjection (Q s)
      ((D.projectedPoincare s).range.map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ)))) ∧
    U 1=1 ∧ (∀ s t, U (s*t)=U s*U t) ∧
    (∀ s, (U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1) ∧
    (∀ s, Q s=U s*Q 1*(U s)ᴴ) ∧
    (∀ b i, («λs» b i : ℂ) =
      ∑ v : Fin (d b), Q 1 (ι ⟨b,(v,i)⟩) (ι ⟨b,(v,i)⟩)) ∧
    (∀ a b : (Σ c : Fin r, Fin (d c) × Fin (m c)),
      averageProjection Q (ι a) (ι b) =
        if a=b then («λs» a.1 a.2.2 / (d a.1:ℝ) : ℝ) else 0) ∧
    (∑ b, (d b:ℝ) *
      (Finset.univ.filter (fun i : Fin (m b) =>
        «λs» b i < (d b:ℝ)*finrank ℂ D.Column/(4*D.rowDim))).card) ≤
      2*(D.rowDim:ℝ)/D.b^2

def data_projected_orbit_coverage_isotypic_target : Prop :=
  ∀ (P : Parameters) (D : Data P), SourceIsotypicCertificate D

end
end Zeta23Arithmetic.Research.Step4Compression.S3

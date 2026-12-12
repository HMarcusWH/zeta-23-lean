import Zeta23Arithmetic.New.Heights.OneDeterminant

/-! Independent statement of the normalized-frame trace estimate in the M42 report. -/

noncomputable section

open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real EuclideanSpace
open scoped InnerProductSpace BigOperators

namespace Step4PR333Expected.M42NormalizedTrace

universe u v w

/-- The averaged trace has the centered dyad error and a single Gram charge. -/
def NormalizedTrace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ι : Type v} {I : Type w} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    (P : I → EuclideanSpace ℂ ι →ₗ[ℂ] V) (W : Submodule ℂ V) (e : ℝ),
    0 < Fintype.card ι → 0 < finrank ℂ W → 0 ≤ e →
    (∀ s, ∑ i, ‖((P s).adjoint ∘ₗ P s - 1) (.single i 1)‖ ≤ e * Fintype.card ι) →
    (∀ s, ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖ ^ 2 ≤ 4 * e * Fintype.card ι) →
    (‖((Fintype.card I : ℝ)⁻¹) • ∑ s,
        dyadSum (stdOrthonormalBasis ℂ V) (fun i => P s (.single i 1))‖ ^ 2 ≤
      (1 + 9 * e) * (Fintype.card ι : ℝ) ^ 2 / finrank ℂ W) →
    ∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
      ((Fintype.card ι : ℝ) / finrank ℂ W) *
        ((n : ℝ) - Real.sqrt (19 * e * finrank ℂ W * n) - e * finrank ℂ W) ≤
      (∑ s : I, ∑ j, ‖(W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s).range.starProjection (z j)‖ ^ 2) /
        (Fintype.card I : ℝ)

end Step4PR333Expected.M42NormalizedTrace

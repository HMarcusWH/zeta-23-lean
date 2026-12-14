import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Independent statements of the M42 projection-average and spectral threshold results. -/

noncomputable section

open Module Finset Fintype LinearMap Submodule Complex
open scoped InnerProductSpace BigOperators

namespace Step4PR333Expected.M42SpectralTrace

universe u v w

/-- The scalar trace defect bounds the size of the low spectrum. -/
def LowCount : Prop :=
  ∀ c d e t : ℝ, 0 < c → 0 < d → 0 ≤ e → 0 ≤ t →
    (c / d) * (t - Real.sqrt (19 * e * d * t) - (1001 / 1000 : ℝ) * e * d) ≤
      (c / d) * (t / 2) → t ≤ 80 * e * d

/-- The arithmetic mean of the orthogonal projections is symmetric. -/
def AverageSymmetric : Prop :=
  ∀ {W : Type u} {I : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype I] (R : I → Submodule ℂ W),
    ((((Fintype.card I : ℂ)⁻¹) • ∑ s : I, (R s).starProjection.toLinearMap) : End ℂ W).IsSymmetric

/-- Its quadratic form equals the mean of the projection energies. -/
def AverageEnergy : Prop :=
  ∀ {W : Type u} {I : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype I] (R : I → Submodule ℂ W) (x : W),
    (⟪x, ((((Fintype.card I : ℂ)⁻¹) • ∑ s : I, (R s).starProjection.toLinearMap) : End ℂ W) x⟫_ℂ).re =
      (∑ s : I, ‖(R s).starProjection x‖ ^ 2) / (Fintype.card I : ℝ)

/-- All orthonormal trace tests imply a lower spectral threshold on most rows. -/
def HalfFromTrace : Prop :=
  ∀ {W : Type u} {I : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype I] [Nonempty I]
    (R : I → Submodule ℂ W) (c e : ℝ),
    0 < c → 0 < finrank ℂ W → 0 ≤ e →
    (∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
      (c / finrank ℂ W) * ((n : ℝ) - Real.sqrt (19 * e * finrank ℂ W * n) -
        (1001 / 1000 : ℝ) * e * finrank ℂ W) ≤
      (∑ s : I, ∑ j, ‖(R s).starProjection (z j)‖ ^ 2) / (Fintype.card I : ℝ)) →
    ∃ H : Submodule ℂ W, (1 - 80 * e) * (finrank ℂ W : ℝ) ≤ finrank ℂ H ∧
      ∀ x : W, (c / (2 * finrank ℂ W)) * ‖H.starProjection x‖ ^ 2 ≤
        (∑ s : I, ‖(R s).starProjection x‖ ^ 2) / (Fintype.card I : ℝ)

/-- The trace is the sum of diagonal inner products in an orthonormal basis. -/
def TraceBasis : Prop :=
  ∀ {C : Type u} {I : Type v} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [FiniteDimensional ℂ C] [Fintype I] (E : End ℂ C) (b : OrthonormalBasis I ℂ C),
    LinearMap.trace ℂ C E = ∑ i, ⟪b i, E (b i)⟫_ℂ

/-- The sum of basis-column norms bounds diagonal tests on any orthonormal family. -/
def DiagonalCharge : Prop :=
  ∀ {C : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [FiniteDimensional ℂ C] [Fintype I] [Fintype J]
    (E : End ℂ C) (b : OrthonormalBasis I ℂ C) (z : J → C),
    Orthonormal ℂ z → (∑ j, (⟪z j, E (z j)⟫_ℂ).re) ≤ ∑ i, ‖E (b i)‖

/-- The real quadratic form is the sum of the real eigenvalues weighted by squared coordinates. -/
def SpectralEnergy : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (T : End ℂ W) (hT : T.IsSymmetric) (x : W),
    (⟪x, T x⟫_ℂ).re = ∑ i : Fin (finrank ℂ W),
      hT.eigenvalues rfl i * ‖⟪hT.eigenvectorBasis rfl i, x⟫_ℂ‖ ^ 2

end Step4PR333Expected.M42SpectralTrace

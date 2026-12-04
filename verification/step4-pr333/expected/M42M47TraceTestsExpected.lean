import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independent Mathlib-only statements of the generic M42 trace tests and
M47 quotient-gain reduction. These fixtures never import candidate proofs or
actual-source arithmetic interfaces. -/
noncomputable section
open Module Finset Submodule
open scoped BigOperators InnerProductSpace

namespace M42M47TraceTestsExpected

def TestTrace : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {κ : Type*} [Fintype κ] (K : Submodule ℂ V) (z : κ → V),
    Orthonormal ℂ z → (∑ j, ‖K.starProjection (z j)‖ ^ 2) ≤ (finrank ℂ K : ℝ)

def NestedCharge : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {κ : Type*} [Fintype κ] (R L : Submodule ℂ V), L ≤ R → ∀ z : κ → V,
    Orthonormal ℂ z → (∑ j, ‖R.starProjection (z j)‖ ^ 2) ≤
      (∑ j, ‖L.starProjection (z j)‖ ^ 2) + ((finrank ℂ R : ℝ) - finrank ℂ L)

def CenteredTest : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (U A J : V) (c d t e : ℝ),
    0 < c → 0 < d → 0 ≤ t → 0 ≤ e → ‖A‖ ^ 2 = d → ‖J‖ ^ 2 = t →
    (⟪A, J⟫_ℂ).re = t → ‖U‖ ^ 2 ≤ (1 + 9 * e) * c ^ 2 / d →
    (1 - 5 * e) * c ≤ (⟪U, A⟫_ℂ).re →
    (c / d) * (t - Real.sqrt (19 * e * d * t)) ≤ (⟪U, J⟫_ℂ).re

def QuotientTest : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (F R : Submodule ℂ W),
    (∑ j : Fin (finrank ℂ Fᗮ), ‖R.starProjection (stdOrthonormalBasis ℂ Fᗮ j : W)‖ ^ 2) ≤
      (finrank ℂ ↥(F ⊔ R) : ℝ) - finrank ℂ F

def Gain : Prop :=
  ∀ {W I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [Fintype I] [Nonempty I] (R : I → Submodule ℂ W) (c e : ℝ),
    (∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
      (c / finrank ℂ W) * ((n : ℝ) - Real.sqrt (19 * e * finrank ℂ W * n) -
        (1001 / 1000 : ℝ) * e * finrank ℂ W) ≤
          (∑ s : I, ∑ j, ‖(R s).starProjection (z j)‖ ^ 2) / (Fintype.card I : ℝ)) →
    ∀ F : Submodule ℂ W, ∃ s : I,
      (c / finrank ℂ W) * ((finrank ℂ W : ℝ) - finrank ℂ F -
        Real.sqrt (19 * e * finrank ℂ W * ((finrank ℂ W : ℝ) - finrank ℂ F)) -
        (1001 / 1000 : ℝ) * e * finrank ℂ W) ≤
          (finrank ℂ ↥(F ⊔ R s) : ℝ) - finrank ℂ F

def PaidGain : Prop :=
  ∀ c d t e x : ℝ, 0 < c → 0 < d → 0 ≤ t → 0 ≤ e →
    (c / d) * (t - Real.sqrt (19 * e * d * t) - (1001 / 1000 : ℝ) * e * d) ≤ x →
    (19 / 20 : ℝ) * (c / d) * (t - 102 * e * d) ≤ x

end M42M47TraceTestsExpected

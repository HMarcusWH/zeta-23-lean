import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitCore

/-! Independent literal expectations for R3 S4 actual source filtration.
Authored before the new candidate bodies, with their exact arithmetic maps,
valuation rings, common rational scale and quantifier order displayed below.
The R2 physical bridge and actual covariance remain separately qualified inputs.
No candidate from S4/UniversalSourceDepth is imported.

Retained arithmetic attribution: Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R3S4UniversalSourceDepthExpected

def scaledProjectedKernelEq : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (q : ℚ) (s : D.G),
    (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing).ker =
      (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing).ker

def physicalSourcePreimageEq : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (q : ℚ) (ϑ : D.MFoldTwist) (s : D.G),
    ((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)).comap
        (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing) =
      ((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)).comap
        (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing)

def markedUniversalSourceDepth : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (φ : D.ramifiedColumns)
    (hφ : (φ : D.Column) ∈ (Data.integralColumns (D := D) :
      Submodule embValRing D.Column)),
    let S : Submodule embValRing D.Column :=
      Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns
    let K := S.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let f := (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing)
    ∃ e : ℕ, e ≤ D.jetCeil p ∧ (p : embValRing)^e • φ ∈ K ⊔ f.ker ∧
      (∀ j < e, (p : embValRing)^j • φ ∉ K ⊔ f.ker) ∧
      ∀ (s : D.G) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • (((q : ℂ) • D.projectedPoincare s) φ))
          ∈ integralForms ι

def markedSumFiltrationLe : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (t : Finset D.G),
    let S : Submodule embValRing D.Column :=
      Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns
    let K := S.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let F : (t → D.ramifiedColumns) →ₗ[embValRing] D.rows :=
      ∑ s : t, (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing).comp
        (LinearMap.proj s)
    let Ksum : Submodule embValRing (t → D.ramifiedColumns) :=
      Submodule.pi Set.univ (fun _ : t => K)
    ∀ (e : ℕ) (x : t → D.ramifiedColumns),
      (p : embValRing)^e • x ∈ Ksum ⊔ F.ker →
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • F x) ∈ integralForms ι

end R3S4UniversalSourceDepthExpected

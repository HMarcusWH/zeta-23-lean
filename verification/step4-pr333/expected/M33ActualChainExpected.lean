import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33ActualArrowDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33TriangleOrderedDefs

/-! Statement-only fixtures for M33 on the literal false-triangle data.
The absolute vacuum tail remains an explicit hypothesis of the estimates. -/
attribute [local instance] Classical.propDecidable
open ComplexInnerProductSpace Fintype Gf NumberField Matrix Parameters Space WeilData Module
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped InnerProductSpace

namespace Step4PR333Expected.M33ActualChain

def RankBudget : Prop :=
  ∀ {P : Parameters} (D : Data P),
    10000 ≤ D.r ∧ 1 ≤ D.m ∧ D.m ≤ D.r ∧ finrank ℚ D.E ≤ D.r ^ 3

def FirstArrowRanks : Prop :=
  ∀ {P : Parameters} (D : Data P),
    card (D.GridIndex false 0 0) = D.r ∧ card (D.GridIndex false 0 1) = 6 * D.r

def IdentityLevel : Prop :=
  ∀ {P : Parameters} (D : Data P),
    (cosetRep D.m33ArrowIdentity).1 ∈
      (D.chosenLevel : Subgroup (Gf D.E (D.GridIndex false 0 0)))

def IdentityCoefficientNorm : Prop :=
  ∀ {P : Parameters} (D : Data P) (i : ℕ), ‖D.m33ArrowVacuum i D.m33ArrowIdentity‖ = 1

def FirstArrowPairing : Prop :=
  ∀ {P : Parameters} (D : Data P) (i : ℕ), i < D.m → ∀ δ : ℝ,
    HasSum (fun γ : D.m33ArrowCoset =>
      if γ = D.m33ArrowIdentity then 0 else ‖D.m33ArrowVacuum i γ‖) δ →
    ∃ c : ℂ, ∀ x y : D.triBase false,
      ‖(D.triangleOrder false (1 : D.MFoldTwist) 0 : ℂ) *
        ⟪D.triLift false 1 i 0 (D.triNegEquiv false i x),
          D.triLift false 1 i 0 (D.triNegEquiv false i y)⟫_ℂ - c * ⟪x, y⟫_ℂ‖
        ≤ ‖c‖ * δ * ‖x‖ * ‖y‖

def ChainGram : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ (S : ℕ → End ℂ (D.triBase false)) (K : ℂ),
      (∀ i < D.m, ∀ x y : D.triBase false,
        (D.triangleOrder false (1 : D.MFoldTwist) 0 : ℂ) *
          ⟪D.triLift false 1 i 0 (D.triNegEquiv false i x),
            D.triLift false 1 i 0 (D.triNegEquiv false i y)⟫_ℂ = ⟪x, S i y⟫_ℂ) ∧
      ∀ x y : D.triBase false,
        ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
          weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ =
          K * ⟪x, m33OrderedGram S D.m 0 y⟫_ℂ

def ChainFactors : Prop :=
  ∀ {P : Parameters} (D : Data P) (ε : ℝ), 0 ≤ ε →
    (∀ i < D.m, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ε ∧
      HasSum (fun γ : D.m33ArrowCoset =>
        if γ = D.m33ArrowIdentity then 0 else ‖D.m33ArrowVacuum i γ‖) δ) →
    ∃ (S : ℕ → End ℂ (D.triBase false)) (c : ℕ → ℂ) (K : ℂ),
      (∀ i < D.m, ∀ y : D.triBase false, ‖S i y - c i • y‖ ≤ ‖c i‖ * ε * ‖y‖) ∧
      ∀ x y : D.triBase false,
        ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
          weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ =
          K * ⟪x, m33OrderedGram S D.m 0 y⟫_ℂ

end Step4PR333Expected.M33ActualChain

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55TraceDefinitions

/-! Exact actual-data statements derived from the M55 archive. The shared
trace interface is definition-only. This file imports no M55 actual proof. -/

open Data Parameters Finset Fintype Function Matrix Real Space
open scoped BigOperators

namespace M55FullActualExpected

def ReachInvariant : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) (y : ∀ _, _),
    D.M55Invariant ϑ y (D.M55Reach ϑ y)

def TerminalPhase : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) (y : ∀ _, _) (w a : ℂ),
    (w = 0 ∨ IsOfFinOrder w) → a ∈ D.M55TerminalSet ϑ y → w * a ∈ D.M55TerminalSet ϑ y

def ActualLabelledTrace : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) {n : ℕ} {Λ : GridDatum ϑ},
    IsTidy n (D.path D.m) Λ → ∀ {y}, FixedByEndLevels ϑ y →
    D.M55LabelledTrace ϑ (n := n) Λ y

def TraceOfLabelled : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) {n : ℕ} {Λ : GridDatum ϑ} {y},
    D.M55LabelledTrace ϑ (n := n) Λ y → D.M55ActualTrace ϑ (n := n) Λ y

def ActualTrace : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) {n : ℕ} {Λ : GridDatum ϑ},
    IsTidy n (D.path D.m) Λ → ∀ {y}, FixedByEndLevels ϑ y →
    D.M55ActualTrace ϑ (n := n) Λ y

def TerminalTest : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) {F : Type*} [NormedField F]
    (y : ∀ _, _) (S : D.M55StagePredicate),
    D.M55Invariant ϑ y S → ∀ (σ : ℂ →+* F) (M : ℂ) (R : ℝ),
    (∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
      ‖σ (M * D.endPairing v' v)‖ ≤ R) →
    ∀ a : ℂ, a ∈ D.M55TerminalSet ϑ y → ‖σ (M * a)‖ ≤ R

def ActualTraceAllTests : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) {n : ℕ} {Λ : GridDatum ϑ} {y},
    D.M55ActualTrace ϑ (n := n) Λ y →
    ∃ N ≤ tupleBound ϑ ^ n, ∃ a : Fin (D.M55TermCount ϑ N) → ℂ,
      (∀ j, a j ∈ D.M55TerminalSet ϑ y) ∧ (endPeriod Λ y = ∑ j, a j) ∧
      ∀ (F : Type) [NormedField F] (S : D.M55StagePredicate),
        D.M55Invariant ϑ y S → ∀ (σ : ℂ →+* F) (M : ℂ) (R : ℝ),
        0 ≤ R → (∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
          ‖σ (M * D.endPairing v' v)‖ ≤ R) →
        (∀ j, ‖σ (M * a j)‖ ≤ R) ∧
        ‖σ (M * endPeriod Λ y)‖ ≤ (D.M55TermCount ϑ N : ℝ) * R ∧
        ((∀ x z : F, ‖x + z‖ ≤ max ‖x‖ ‖z‖) → ‖σ (M * endPeriod Λ y)‖ ≤ R)

def LocalInvariantSupply : Prop :=
  ∀ {P : Parameters} (D : Data P), ∃ N : ℕ, N ≠ 0 ∧
    (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∀ {ϑ : D.MFoldTwist} {y : ∀ _, _} {p : ℕ} [Fact p.Prime] [PadicPlace p],
      p.Coprime ϑ.levelNorm →
      (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
      ∃ S : D.M55StagePredicate, D.M55Invariant ϑ y S ∧
        ∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
          ‖ιₚ ((N : ℂ) * D.endPairing v' v)‖ ≤ 1

def BranchingPrice : Prop :=
  ∀ {P : Parameters} (D : Data P),
    let L : ℕ := D.b₁ * D.r ^ 4
    ((L : ℝ) ^ L) ^ 3 ≤ exp (D.x ^ 99 * D.b ^ 2)

def ArchInvariantSupply : Prop :=
  ∀ {P : Parameters} (D : Data P) {y : ∀ _, _} (σ : ℂ ≃+* ℂ) (B : Bool → ℝ),
    (∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) →
    ∃ S : D.M55StagePredicate, D.M55Invariant 1 y S ∧
      ∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint 1 g) v →
        ‖σ (D.endPairing v' v)‖ ≤
          (exp (D.x ^ 99 * D.b ^ 2)) ^ (2 * D.m + 1) * sqrt (B false) * sqrt (B true)

def FixedTraceLocal : Prop :=
  ∀ {P : Parameters} (D : Data P) {ϑ : D.MFoldTwist} {n : ℕ} {Λ : GridDatum ϑ},
    IsTidy n (D.path D.m) Λ → ∀ {y}, FixedByEndLevels ϑ y →
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∃ q ≤ tupleBound ϑ ^ n, ∃ a : Fin (D.M55TermCount ϑ q) → ℂ,
      (∀ i, a i ∈ D.M55TerminalSet ϑ y) ∧ (endPeriod Λ y = ∑ i, a i) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
        (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
        (∀ i, ‖ιₚ ((N : ℂ) * a i)‖ ≤ 1) ∧ ‖ιₚ ((N : ℂ) * endPeriod Λ y)‖ ≤ 1

def ArchOfFixedTrace : Prop :=
  ∀ {P : Parameters} (D : Data P) {Λ : GridDatum (1 : D.MFoldTwist)} {y}
    (q : ℕ) (a : Fin (D.M55TermCount 1 q) → ℂ),
    (∀ i, a i ∈ D.M55TerminalSet 1 y) → (endPeriod Λ y = ∑ i, a i) →
    ∀ (σ : ℂ ≃+* ℂ) (B : Bool → ℝ),
    (∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) →
    let R := (exp (D.x ^ 99 * D.b ^ 2)) ^ (2 * D.m + 1) * sqrt (B false) * sqrt (B true)
    (∀ i, ‖σ (a i)‖ ≤ R) ∧ ‖σ (endPeriod Λ y)‖ ≤ (D.M55TermCount 1 q : ℝ) * R

def TwoSidedTrace : Prop :=
  ∀ {P : Parameters} (D : Data P) {n : ℕ} {Λ : GridDatum (1 : D.MFoldTwist)},
    IsTidy n (D.path D.m) Λ → ∀ {y}, FixedByEndLevels 1 y →
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∃ q ≤ tupleBound (1 : D.MFoldTwist) ^ n, ∃ a : Fin (D.M55TermCount 1 q) → ℂ,
      (∀ i, a i ∈ D.M55TerminalSet 1 y) ∧ (endPeriod Λ y = ∑ i, a i) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime] [PadicPlace p], p.Coprime (1 : D.MFoldTwist).levelNorm →
        (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
        (∀ i, ‖ιₚ ((N : ℂ) * a i)‖ ≤ 1) ∧ ‖ιₚ ((N : ℂ) * endPeriod Λ y)‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (B : Bool → ℝ),
        (∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) →
        let R := (exp (D.x ^ 99 * D.b ^ 2)) ^ (2 * D.m + 1) * sqrt (B false) * sqrt (B true)
        (∀ i, ‖σ (a i)‖ ≤ R) ∧ ‖σ (endPeriod Λ y)‖ ≤ (D.M55TermCount 1 q : ℝ) * R)

def ActualCountBound : Prop :=
  ∀ {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) (N n : ℕ) (G : ℝ),
    0 ≤ G → (N : ℝ) ≤ G ^ n →
    (∀ z j, j ≤ D.m → (Nat.card (StdClasses (endLevel ϑ z j)) : ℝ) ≤ G) →
    (D.M55TermCount ϑ N : ℝ) ≤ G ^ (n + 2 * D.m + 1)

def ActualTupleCap : Prop :=
  ∀ {P : Parameters} (D : Data P),
    (tupleBound (1 : D.MFoldTwist) : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2)

def ActualClassCap : Prop :=
  ∀ {P : Parameters} (D : Data P) (z : Bool) (j : ℕ), j ≤ D.m →
    (Nat.card (StdClasses (endLevel (1 : D.MFoldTwist) z j)) : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2)

def ArchFullPriceOfTrace : Prop :=
  ∀ {P : Parameters} (D : Data P) {Λ : GridDatum (1 : D.MFoldTwist)} {y} (q : ℕ),
    q ≤ tupleBound (1 : D.MFoldTwist) ^ (4 * D.m + 2 * D.m * D.m) →
    ∀ a : Fin (D.M55TermCount 1 q) → ℂ,
    (∀ i, a i ∈ D.M55TerminalSet 1 y) → (endPeriod Λ y = ∑ i, a i) →
    ∀ (σ : ℂ ≃+* ℂ) (B : Bool → ℝ),
    (∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) →
    ‖σ (endPeriod Λ y)‖ ≤ exp (25 * D.x ^ 100 * D.b ^ 2) * sqrt (B false) * sqrt (B true)

end M55FullActualExpected

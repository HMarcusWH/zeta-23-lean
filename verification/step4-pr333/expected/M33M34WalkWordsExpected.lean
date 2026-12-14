import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33M34WalkWordsDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Independent statements of the finite walk and word bounds.
The recursions come from a definition-only interface, with no candidate imports. -/

open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace M33M34WalkWordsExpected

def WalkMassBound : Prop :=
  ∀ {X : Type*} (vertices : Finset X) (edge : X → X → ℝ) (s : ℝ),
    0 ≤ s → (∀ x y, 0 ≤ edge x y) →
      (∀ x, (∑ y ∈ vertices, edge x y) ≤ s) →
    ∀ n x, 0 ≤ m33WalkMass vertices edge n x ∧ m33WalkMass vertices edge n x ≤ s ^ n

def GeometricPartial : Prop :=
  ∀ (s : ℝ), 0 ≤ s → s < 1 → ∀ (N : ℕ),
    (∑ n ∈ Finset.range N, s ^ (n + 1)) ≤ s / (1 - s)

def WalkTailBound : Prop :=
  ∀ {X : Type*} (vertices : Finset X) (edge : X → X → ℝ) (s : ℝ),
    0 ≤ s → s < 1 → (∀ x y, 0 ≤ edge x y) →
      (∀ x, (∑ y ∈ vertices, edge x y) ≤ s) →
    ∀ (N : ℕ) (x : X), (∑ n ∈ Finset.range N, m33WalkMass vertices edge (n + 1) x)
      ≤ s / (1 - s)

def CoarseStepWeight : Prop :=
  ∀ (q r : ℝ), 2 ≤ q → 0 ≤ r →
    (2 * q ^ r) * q ^ (-(3 * r / 2)) ≤ q ^ (-(r / 2 - 1))

def GeometricPrice : Prop :=
  ∀ (r m s : ℝ), 1 ≤ r → 1 ≤ m → m ≤ r → 0 ≤ s → s ≤ 1 / (400 * r) →
    s < 1 ∧ s / (1 - s) ≤ 1 / (200 * m)

def WalkMassPathSum : Prop :=
  ∀ {X : Type*} [Fintype X] (edge : X → X → ℝ) (n : ℕ) (x : X),
    m33WalkMass Finset.univ edge n x = ∑ f : Fin n → X, m33PathWeight edge n x f

def SelectedPathMass : Prop :=
  ∀ {X : Type*} [Fintype X] (edge : X → X → ℝ), (∀ x y, 0 ≤ edge x y) →
    ∀ (n : ℕ) (x : X) (paths : Finset (Fin n → X)),
      (∑ f ∈ paths, m33PathWeight edge n x f) ≤ m33WalkMass Finset.univ edge n x

def RationalTail : Prop :=
  ∀ (l N : ℕ), (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 2) ^ (l + 2))
    ≤ 1 / (2 : ℝ) ^ l

def PowTwoDominates : Prop :=
  ∀ (k : ℕ), 64 ≤ k → 1600 * (2 * k + 3) ^ 4 ≤ 2 ^ k

def LargeRankPower : Prop :=
  ∀ (r : ℕ), 10000 ≤ r → 1600 * r ^ 4 ≤ 2 ^ (r / 2 - 1)

def FinitePathReceipt : Prop :=
  ∀ {J X : Type*} [Fintype X] (u : Finset J) (weight : J → ℝ) (edge : X → X → ℝ)
    (s : ℝ), 0 ≤ s → s < 1 → (∀ x y, 0 ≤ edge x y) → (∀ x, (∑ y : X, edge x y) ≤ s) →
    ∀ (N : ℕ) (x : X) (paths : ∀ n : ℕ, Finset (Fin (n + 1) → X)),
      (∑ j ∈ u, weight j) ≤ (∑ n ∈ Finset.range N, ∑ f ∈ paths n, m33PathWeight edge (n + 1) x f) →
      (∑ j ∈ u, weight j) ≤ s / (1 - s)

def HasSumOfFiniteBound : Prop :=
  ∀ {J : Type*} (weight : J → ℝ) (B : ℝ), (∀ j, 0 ≤ weight j) →
    (∀ u : Finset J, (∑ j ∈ u, weight j) ≤ B) →
    ∃ delta : ℝ, 0 ≤ delta ∧ delta ≤ B ∧ HasSum weight delta

def MemWords : Prop :=
  ∀ {A : Type*} (letters : Finset A) (n : ℕ) (l : List A),
    l ∈ m34Words letters n ↔ l.length = n ∧ ∀ a ∈ l, a ∈ letters

def WordPriceNonneg : Prop :=
  ∀ {A : Type*} (weight : A → ℝ), (∀ a, 0 ≤ weight a) →
    ∀ (l : List A), 0 ≤ m34WordPrice weight l

def WordMass : Prop :=
  ∀ {A : Type*} (letters : Finset A) (weight : A → ℝ) (n : ℕ),
    (∑ l ∈ m34Words letters n, m34WordPrice weight l) = (∑ a ∈ letters, weight a) ^ n

def FiniteWordBound : Prop :=
  ∀ {A J : Type*} (u : Finset J) (code : J → List A) (price : J → ℝ)
    (weight : A → ℝ) (s : ℝ), 0 ≤ s → s < 1 → (∀ a, 0 ≤ weight a) →
    (∀ T : Finset A, ∑ a ∈ T, weight a ≤ s) →
    Set.InjOn code (↑u : Set J) → (∀ j ∈ u, code j ≠ []) →
    (∀ j ∈ u, price j ≤ m34WordPrice weight (code j)) →
    (∑ j ∈ u, price j) ≤ s / (1 - s)

def NormalizeWord : Prop :=
  ∀ {G L I : Type*} [Group G] (K : Subgroup G) (kind : L → I) (step : L → G)
    (D : I → G → Prop),
    (∀ i g, D i g → ∃ a : L, kind a = i ∧ (step a)⁻¹ * g ∈ K) →
    (∀ i k g, k ∈ K → D i g → D i (k * g)) →
    ∀ (l : List (I × G)), (∀ p ∈ l, D p.1 p.2) → ∀ k ∈ K,
      ∃ word : List L, word.map kind = l.map Prod.fst ∧
        ((word.map step).prod)⁻¹ * (k * (l.map Prod.snd).prod) ∈ K

end M33M34WalkWordsExpected

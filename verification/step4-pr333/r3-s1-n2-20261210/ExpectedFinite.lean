import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic

/-!
Independent literal proposition for the Round 3 finite-cutoff recurrence
transfer. This fixture imports no Round 3 candidate and is authored before
the corresponding proof body. Freezing it is not a compiler receipt.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators

namespace Verification.Step4.R3S1N2ExpectedFinite

universe u

def RecurrentFiniteWeight : Prop :=
  ∀ {α : Type u} (w : α → ℝ), (∀ a, 0 ≤ w a) →
    ∀ (s : Finset α) (G : Set α) (snapshots : ℕ → Finset α),
    (∀ n, snapshots n ⊆ s) →
    (∀ a ∈ s, a ∉ G → ∀ᶠ n : ℕ in atTop, a ∉ snapshots n) →
    ∀ L : ℝ,
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ L ≤ ∑ a ∈ snapshots n, w a) →
    L ≤ ∑ a ∈ s, G.indicator w a

end Verification.Step4.R3S1N2ExpectedFinite

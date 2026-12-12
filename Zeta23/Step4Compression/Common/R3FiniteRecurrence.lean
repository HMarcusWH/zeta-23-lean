import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Real.Basic

/-!
# Recurrent mass at a fixed finite cutoff

A lower bound seen at arbitrarily late observations survives after all
nonpersistent labels in one fixed finite carrier have disappeared. The
carrier is fixed before the observation index. No bounded absolute bad mass,
infinite-sum interchange, or intersection of merely cofinal events is used.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators

namespace Zeta23.Step4Compression.Common

/-- Recurrent snapshot mass in one fixed finite carrier is bounded above by
the mass of its static surviving labels. Every discarded label has its own
eventual exclusion threshold; only these finitely many thresholds are joined.
-/
theorem recurrent_finite_weight_le_static_weight
    {α : Type*} (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (s : Finset α) (G : Set α) (snapshots : ℕ → Finset α)
    (hsub : ∀ n, snapshots n ⊆ s)
    (hpersist : ∀ a ∈ s, a ∉ G → ∀ᶠ n : ℕ in atTop, a ∉ snapshots n)
    (L : ℝ)
    (hrec : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ L ≤ ∑ a ∈ snapshots n, w a) :
    L ≤ ∑ a ∈ s, G.indicator w a := by
  classical
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, a ∉ G → a ∉ snapshots n := by
    apply (Filter.eventually_all_finset s).2
    intro a ha
    by_cases hG : a ∈ G
    · exact Filter.Eventually.of_forall (fun _ h => (h hG).elim)
    · exact (hpersist a ha hG).mono (fun _ hn _ => hn)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfinite
  obtain ⟨n, hn, hmass⟩ := hrec N
  have hgood (a : α) (ha : a ∈ snapshots n) : a ∈ G := by
    by_contra hnot
    exact (hN n hn a (hsub n ha) hnot) ha
  have hnonneg (a : α) : 0 ≤ G.indicator w a := by
    by_cases hG : a ∈ G
    · simpa only [Set.indicator_of_mem hG] using hw a
    · simp only [Set.indicator_of_notMem hG, le_refl]
  calc
    L ≤ ∑ a ∈ snapshots n, w a := hmass
    _ = ∑ a ∈ snapshots n, G.indicator w a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (Set.indicator_of_mem (hgood a ha) w).symm
    _ ≤ ∑ a ∈ s, G.indicator w a :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub n) (fun a _ _ => hnonneg a)

end Zeta23.Step4Compression.Common

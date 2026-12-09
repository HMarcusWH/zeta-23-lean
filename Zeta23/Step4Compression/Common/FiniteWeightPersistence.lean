import Mathlib

/-!
# Finite mass bounds for persistently bad labels

For a nonnegative weight, a uniform mass bound on finite snapshots controls
the mass of every label set whose members eventually remain in the snapshots.
Only finitely many label-dependent thresholds are synchronized at a time.
No exchange of an infinite sum and a limit is assumed.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology

namespace Zeta23.Step4Compression.Common

/-- A set of labels that eventually belong to finite snapshots of uniformly
bounded nonnegative weight has summable weight.  The snapshot bound is an
explicit hypothesis, and each eventual-membership threshold may depend on
the label. -/
theorem summable_indicator_of_bounded_persistent_snapshots
    {α : Type*} (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (A : Set α) (snapshots : ℕ → Finset α) (K : ℝ)
    (hbound : ∀ n, ∑ a ∈ snapshots n, w a ≤ K)
    (hpersist : ∀ a ∈ A, ∀ᶠ n : ℕ in atTop, a ∈ snapshots n) :
    Summable (A.indicator w) := by
  classical
  have hnonneg : ∀ a, 0 ≤ A.indicator w a := by
    intro a
    by_cases ha : a ∈ A
    · simpa only [Set.indicator_of_mem ha] using hw a
    · simp only [Set.indicator_of_notMem ha, le_refl]
  have hfinite (s : Finset α) :
      ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, a ∈ A → a ∈ snapshots n := by
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert a s ha ih =>
      have hthis : ∀ᶠ n : ℕ in atTop, a ∈ A → a ∈ snapshots n := by
        by_cases hA : a ∈ A
        · exact (hpersist a hA).mono (fun n hn _ => hn)
        · exact Filter.Eventually.of_forall (fun _ h => (hA h).elim)
      filter_upwards [ih, hthis] with n hn hna
      intro b hb hA
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hna hA
      · exact hn b hb hA
  apply summable_of_sum_le hnonneg (c := K)
  intro s
  obtain ⟨n, hn⟩ := (hfinite s).exists
  have hsub : s.filter (fun a => a ∈ A) ⊆ snapshots n := by
    intro a ha
    obtain ⟨has, haA⟩ := Finset.mem_filter.mp ha
    exact hn a has haA
  calc
    ∑ a ∈ s, A.indicator w a = ∑ a ∈ s.filter (fun a => a ∈ A), w a := by
      simp only [Finset.sum_filter, Set.indicator]
    _ ≤ ∑ a ∈ snapshots n, w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw a)
    _ ≤ K := hbound n

end Zeta23.Step4Compression.Common

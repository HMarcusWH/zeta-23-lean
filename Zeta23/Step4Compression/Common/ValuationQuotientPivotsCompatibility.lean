import Zeta23.Step4Compression.Common.ValuationQuotientPivots

/-! Historical S34+ interfaces preserved alongside the canonical S4 quotient
pivot API. Ring-only extraction retains its weaker hypotheses. The standalone
independence result applies to any supplied irredundant subfamily. The final
wrapper only reorders the canonical conjunction; it is not another arithmetic
supplier or a new price estimate.

Expected signatures were independently frozen before this implementation in
commit a34e241d6c112e60249bf2a000e8fd3169d020b4.
-/
noncomputable section
open Finset Submodule
open scoped BigOperators
namespace Zeta23.Step4Compression.Common

/-- Delete precisely the redundant generators modulo the integral submodule.
The remaining subfamily covers the original family modulo that submodule. -/
theorem exists_irredundant_span_modulo {O V I : Type*} [CommRing O]
    [AddCommGroup V] [Module O V] [DecidableEq I] (y : I → V) (N : Submodule O V)
    (s : Finset I) :
    ∃ t ⊆ s,
      (∀ i ∈ s, y i ∈ span O (y '' (t : Set I)) ⊔ N) ∧
      ∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hirr : ∀ i ∈ s,
      y i ∉ span O (y '' ((s.erase i : Finset I) : Set I)) ⊔ N
  · refine ⟨s, Subset.rfl, ?_, hirr⟩
    intro i hi
    exact Submodule.mem_sup_left (subset_span ⟨i, hi, rfl⟩)
  · simp only [not_forall, not_not, not_imp] at hirr
    obtain ⟨i, hi, hred⟩ := hirr
    obtain ⟨t, hts, hgen, ht⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
    refine ⟨t, hts.trans (Finset.erase_subset _ _), ?_, ht⟩
    have hle : span O (y '' ((s.erase i : Finset I) : Set I)) ⊔ N ≤
        span O (y '' (t : Set I)) ⊔ N := by
      refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
      rintro _ ⟨j, hj, rfl⟩
      exact hgen j hj
    intro j hj
    by_cases hji : j = i
    · subst j
      exact hle hred
    · exact hgen j (Finset.mem_erase.mpr ⟨hji, hj⟩)

/-- Valuation maximal-coefficient elimination shows that a family
irredundant modulo N is already independent over the fraction field. -/
theorem independent_of_irredundant_span_modulo {K V Γ I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Γ] [DecidableEq I] (O : Subring K) (v : K → Γ)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (t : Finset I)
    (hirr : ∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) :
    LinearIndependent K (fun i : t => y i) := by
  classical
  obtain ⟨s, hst, hli, hspan⟩ := exists_independent_integral_span O v nonzero integral y t
  have hts : t ⊆ s := by
    intro i hi
    by_contra his
    apply hirr i hi
    apply Submodule.mem_sup_left
    have hym : y i ∈ span O (y '' (t : Set I)) := subset_span ⟨i, hi, rfl⟩
    rw [← hspan] at hym
    apply (Submodule.span_mono ?_) hym
    apply Set.image_mono
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, hst hj⟩
    intro hji
    subst j
    exact his hj
  have hs : s = t := Finset.Subset.antisymm hst hts
  subst s
  exact hli

/-- Clear every original row, charging only individual factors on a
subfamily irredundant modulo N. Repetitions and empty families are included. -/
theorem exists_irredundant_quotient_pivot_matrix {K V Γ I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Γ] [Fintype I] [DecidableEq I]
    (O : Subring K) (v : K → Γ) (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I,
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) →
        ∃ A : Matrix I I O, A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N := by
  obtain ⟨t, hN, hLI, hIrr, hMat⟩ :=
    exists_quotient_pivot_matrix O v nonzero integral y N
  exact ⟨t, hIrr, hN, hLI, hMat⟩

end Zeta23.Step4Compression.Common

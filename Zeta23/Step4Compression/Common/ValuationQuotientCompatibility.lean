import Zeta23.Step4Compression.Common.ValuationQuotientPivots

/-!
Compatibility interfaces retained from the S34+ quotient-pivot candidate.
The canonical quotient and arbitrary recombination results remain in
`ValuationQuotientPivots`. This module keeps the weaker ring-only extraction
interface and separately callable irredundancy-to-independence interface.
The final scalar-matrix theorem only reorders the canonical conjunctions;
it supplies no new arithmetic affordability estimate or actual index bound.
The independent literal expected fixture was frozen in consolidation commit
f1dfeb2428a079a42f33edccc2e569dda79dc428 before these new module bodies.
-/
noncomputable section
open Finset Submodule Module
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
  by_contra hind
  obtain ⟨c, hsum, j, hj, hj0⟩ := not_linearIndepOn_finset_iff.mp hind
  obtain ⟨i, hi, hmax⟩ := t.exists_max_image (fun x => v (c x)) ⟨j, hj⟩
  have hi0 : c i ≠ 0 := by
    intro hz
    have h := hmax j hj
    rw [hz] at h
    exact (nonzero _ hj0).not_ge h
  let M := span O (y '' ((t.erase i : Finset I) : Set I))
  have hrel : ∑ x ∈ t, (c x / c i) • y x = 0 := by
    simpa [div_eq_inv_mul, mul_smul, Finset.smul_sum] using
      congrArg (fun z : V => (c i)⁻¹ • z) hsum
  rw [← t.add_sum_erase _ hi, div_self hi0, one_smul] at hrel
  have hmem : y i ∈ M := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    apply M.neg_mem
    apply M.sum_mem
    intro x hx
    let a : O := ⟨c x / c i, integral _ _ hi0 (hmax x (Finset.mem_of_mem_erase hx))⟩
    exact M.smul_mem a (subset_span ⟨x, hx, rfl⟩)
  exact hirr i hi (Submodule.mem_sup_left hmem)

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
  obtain ⟨t, hN, hli, hirr, hmat⟩ :=
    exists_quotient_pivot_matrix O v nonzero integral y N
  exact ⟨t, hirr, hN, hli, hmat⟩

end Zeta23.Step4Compression.Common

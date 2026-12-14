import Zeta23.Step4Compression.Common.ValuationPivotMatrix

/-! Choose pivots modulo the integral target before charging denominators.

Field-independent nonintegral rows can still be redundant modulo the target
module. A finite irredundant generating subfamily for that quotient is
field-independent, by max-valuation elimination, and suffices for the same
block-triangular clearing construction. No arithmetic price bound is assumed
or concluded by the extraction theorem.
-/

noncomputable section
open Finset Submodule
open scoped BigOperators

namespace Zeta23.Step4Compression.Common

/-- Choose a finite family that is irredundant modulo `N`, not merely in its
ordinary integral span. Max-valuation elimination shows that such a family
is also independent over the fraction field. Empty families are included. -/
theorem exists_irredundant_integral_span_mod {K V Gamma I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Gamma] [DecidableEq I]
    (O : Subring K) (v : K → Gamma)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (s : Finset I) :
    ∃ t ⊆ s, LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      span O (y '' (t : Set I)) ⊔ N = span O (y '' (s : Set I)) ⊔ N := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hmin : ∀ i ∈ s, y i ∉ span O (y '' ((s.erase i : Finset I) : Set I)) ⊔ N
  · obtain ⟨t, hts, hli, hspan⟩ := exists_independent_integral_span O v nonzero integral y s
    have hst : s ⊆ t := by
      intro i hi
      by_contra hit
      apply hmin i hi
      apply Submodule.mem_sup_left
      have hym : y i ∈ span O (y '' (s : Set I)) := subset_span ⟨i, hi, rfl⟩
      rw [← hspan] at hym
      apply (Submodule.span_mono ?_) hym
      apply Set.image_mono
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, hts hj⟩
      intro hji
      subst j
      exact hit hj
    have ht : t = s := Finset.Subset.antisymm hts hst
    subst t
    exact ⟨s, Subset.rfl, hli, hmin, rfl⟩
  · simp only [not_forall, not_not] at hmin
    obtain ⟨i, hi, him⟩ := hmin
    have hspan : span O (y '' (s : Set I)) ⊔ N =
        span O (y '' ((s.erase i : Finset I) : Set I)) ⊔ N := by
      apply le_antisymm
      · apply sup_le
        · apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          by_cases hji : j = i
          · subst j
            exact him
          · exact Submodule.mem_sup_left (subset_span ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, rfl⟩)
        · exact le_sup_right
      · exact sup_le_sup
          (Submodule.span_mono (Set.image_mono (by
            intro j hj
            exact Finset.mem_of_mem_erase hj))) le_rfl
    obtain ⟨t, hts, hli, hmin, hteq⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
    exact ⟨t, hts.trans (Finset.erase_subset _ _), hli, hmin, hteq.trans hspan.symm⟩

/-- The clearing matrix can use pivots irredundant modulo integral rows.
Consequently two independent nonintegral rows whose difference is integral
need not both contribute a determinant factor. The matrix still acts on the
original list, with its original index type. -/
theorem exists_quotient_pivot_matrix {K V Gamma I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Gamma] [Fintype I] [DecidableEq I]
    (O : Subring K) (v : K → Gamma) (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N := by
  classical
  obtain ⟨t, _, hli, hmin, hspan⟩ :=
    exists_irredundant_integral_span_mod O v nonzero integral y N Finset.univ
  refine ⟨t, fun i hi hn => hmin i hi (Submodule.mem_sup_right hn), hli, hmin, fun b hb => ?_⟩
  refine integral_span_clearing_matrix y N t b ?_ hb
  intro i
  have hm : y i ∈ span O (y '' ((Finset.univ : Finset I) : Set I)) ⊔ N := by
    apply Submodule.mem_sup_left
    exact subset_span ⟨i, by simp, rfl⟩
  rw [← hspan, Set.image_eq_range] at hm
  exact hm

/-- Lift an arbitrary clearing matrix on a quotient-spanning subfamily to
all original rows without changing its determinant. A non-diagonal pivot
matrix may be substantially cheaper than clearing each pivot separately.
The block construction generalizes `integral_span_clearing_matrix`. -/
theorem integral_span_recombination_matrix {O V I : Type*} [CommRing O]
    [AddCommGroup V] [Module O V] [Fintype I] [DecidableEq I] (y : I → V)
    (N : Submodule O V) (t : Finset I) (B : Matrix t t O)
    (hspan : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hclear : ∀ i : t, ∑ j : t, B i j • y j ∈ N) :
    ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N := by
  classical
  let e := Equiv.sumCompl (fun i => i ∈ t)
  have he (j : {i // i ∉ t}) : ∃ c : t → O, -(∑ k, c k • y k) + y j ∈ N := by
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (hspan j)
    rw [← Fintype.range_linearCombination] at hz
    obtain ⟨c, rfl⟩ := hz
    refine ⟨c, ?_⟩
    rw [← hzw, Fintype.linearCombination_apply, neg_add_cancel_left]
    exact hw
  choose c hc using he
  let C : Matrix {i // i ∉ t} t O := Matrix.of fun j k => - c j k
  let A := Matrix.fromBlocks B 0 C (1 : Matrix {i // i ∉ t} {i // i ∉ t} O)
  refine ⟨Matrix.reindex e e A, ?_, ?_⟩
  · rw [Matrix.det_reindex_self]
    exact (Matrix.det_fromBlocks_zero₁₂ B C 1).trans
      (by rw [Matrix.det_one, mul_one])
  · intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [← e.sum_comp]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases i with
    | inl i =>
      change (∑ j : t, B i j • y j) +
        (∑ j : {i // i ∉ t}, (0 : O) • y j) ∈ N
      simpa using hclear i
    | inr i =>
      change (∑ j : t, -c i j • y j) +
        (∑ j : {i // i ∉ t}, (1 : Matrix _ _ O) i j • y j) ∈ N
      simpa [Matrix.one_apply, ite_smul, -Finset.univ_eq_attach] using hc i

/-- Quotient pivots can be selected before any particular clearing matrix
is supplied. Every later matrix on those pivots lifts with no extra cost. -/
theorem exists_quotient_pivot_recombination_matrix {K V Gamma I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Gamma] [Fintype I] [DecidableEq I]
    (O : Subring K) (v : K → Gamma) (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ B : Matrix t t O, (∀ i : t, ∑ j : t, B i j • y j ∈ N) →
        ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N := by
  classical
  obtain ⟨t, _, hli, hmin, hspan⟩ :=
    exists_irredundant_integral_span_mod O v nonzero integral y N Finset.univ
  refine ⟨t, fun i hi hn => hmin i hi (Submodule.mem_sup_right hn), hli, hmin, fun B hB => ?_⟩
  refine integral_span_recombination_matrix y N t B ?_ hB
  intro i
  have hm : y i ∈ span O (y '' ((Finset.univ : Finset I) : Set I)) ⊔ N := by
    apply Submodule.mem_sup_left
    exact subset_span ⟨i, by simp, rfl⟩
  rw [← hspan, Set.image_eq_range] at hm
  exact hm

end Zeta23.Step4Compression.Common

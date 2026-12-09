import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Finset Submodule Module
open scoped BigOperators

namespace Zeta23.Step4Compression.Common

/-- At a valuation place, any finite list of vectors contains a field-independent
subfamily spanning the same module over the integral ring. In a dependence we
eliminate the term whose coefficient has largest valuation norm. -/
theorem exists_independent_integral_span {K V Γ I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Γ] (O : Subring K) (v : K → Γ)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O) (y : I → V) (s : Finset I) :
    ∃ t ⊆ s, LinearIndependent K (fun i : t => y i) ∧
      span O (y '' (t : Set I)) = span O (y '' (s : Set I)) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hind : LinearIndepOn K y (s : Set I)
  · exact ⟨s, Subset.rfl, hind, rfl⟩
  obtain ⟨c, hsum, j, hj, hj0⟩ := not_linearIndepOn_finset_iff.mp hind
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun x => v (c x)) ⟨j, hj⟩
  have hi0 : c i ≠ 0 := by
    intro hz
    have h := hmax j hj
    rw [hz] at h
    exact (nonzero _ hj0).not_ge h
  let N := span O (y '' ((s.erase i : Finset I) : Set I))
  have hrel : ∑ x ∈ s, (c x / c i) • y x = 0 := by
    simpa [div_eq_inv_mul, mul_smul, Finset.smul_sum] using
      congrArg (fun z : V => (c i)⁻¹ • z) hsum
  rw [← s.add_sum_erase _ hi, div_self hi0, one_smul] at hrel
  have hmem : y i ∈ N := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    apply N.neg_mem
    apply N.sum_mem
    intro x hx
    let a : O := ⟨c x / c i, integral _ _ hi0 (hmax x (Finset.mem_of_mem_erase hx))⟩
    exact N.smul_mem a (subset_span ⟨x, hx, rfl⟩)
  have hsp : span O (y '' (s : Set I)) = N := by
    rw [← Finset.insert_erase hi, Finset.coe_insert, Set.image_insert_eq]
    exact span_insert_eq_span hmem
  obtain ⟨t, hsub, hli, he⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
  exact ⟨t, hsub.trans (Finset.erase_subset _ _), hli, he.trans hsp.symm⟩

/-- Eliminate each nonpivot using integral linear combinations of the pivot
rows. The resulting block triangular matrix charges exactly the product of
the pivot clearances and keeps the original row indices. -/
theorem integral_span_clearing_matrix {O V I : Type*} [CommRing O]
    [AddCommGroup V] [Module O V] [Fintype I] [DecidableEq I] (y : I → V)
    (N : Submodule O V) (t : Finset I) (b : t → O)
    (hspan : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hclear : ∀ j : t, b j • y j ∈ N) :
    ∃ A : Matrix I I O, A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N := by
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
  let A := Matrix.fromBlocks (Matrix.diagonal b) 0 C (1 : Matrix {i // i ∉ t} {i // i ∉ t} O)
  refine ⟨Matrix.reindex e e A, ?_, ?_⟩
  · rw [Matrix.det_reindex_self]
    exact (Matrix.det_fromBlocks_zero₁₂ (Matrix.diagonal b) C 1).trans
      (by rw [Matrix.det_diagonal, Matrix.det_one, mul_one])
  · intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [← e.sum_comp]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases i with
    | inl i =>
      change (∑ j : t, Matrix.diagonal b i j • y j) +
        (∑ j : {i // i ∉ t}, (0 : O) • y j) ∈ N
      simpa [Matrix.diagonal_apply, ite_smul, -Finset.univ_eq_attach] using hclear i
    | inr i =>
      change (∑ j : t, -c i j • y j) +
        (∑ j : {i // i ∉ t}, (1 : Matrix _ _ O) i j • y j) ∈ N
      simpa [Matrix.one_apply, ite_smul, -Finset.univ_eq_attach] using hc i

/-- Compress the nonintegral rows before charging the determinant. The
pivot set can be chosen independently of the factors used to clear it. -/
theorem exists_nonintegral_pivot_matrix {K V Γ I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Γ] [Fintype I] [DecidableEq I]
    (O : Subring K) (v : K → Γ) (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O) (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N := by
  classical
  let s := Finset.univ.filter (fun i => y i ∉ N)
  obtain ⟨t, hts, hi, he⟩ := exists_independent_integral_span O v nonzero integral y s
  refine ⟨t, fun i h => (Finset.mem_filter.mp (hts h)).2, hi, fun b hb => ?_⟩
  refine integral_span_clearing_matrix y N t b ?_ hb
  intro i
  by_cases hm : y i ∈ N
  · exact Submodule.mem_sup_right hm
  · apply Submodule.mem_sup_left
    have him : y i ∈ span O (y '' (s : Set I)) :=
      subset_span ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    rw [← he, Set.image_eq_range] at him
    exact him

end Zeta23.Step4Compression.Common

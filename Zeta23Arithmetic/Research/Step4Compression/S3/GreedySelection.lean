import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

noncomputable section
open Module
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

/-- Finite greedy core, exact distinct-index bookkeeping. The next step is
the projection-to-gain theorem for each generated span. -/
theorem greedy_coverage_core (I : Type*) [Fintype I] [DecidableEq I]
    (r : Finset I → ℕ) (D H q : ℕ) (μ : ℝ)
    (hμ : 0<μ) (hμ1 : μ≤1) (hH : H≤D) (_hr : ∀ t, r t≤D)
    (hgain : ∀ t, r t<H → ∃ i∉t,
      μ*((H:ℝ)-r t) ≤ (r (insert i t):ℝ)-r t) :
    ∃ t : Finset I, t.card≤q ∧
      (H:ℝ)-r t ≤ (D:ℝ)*(1-μ)^q := by
  have hp : 0≤1-μ := sub_nonneg.mpr hμ1
  induction q with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    simp only [pow_zero,mul_one]
    have hHd : (H:ℝ)≤D := by exact_mod_cast hH
    have h0 : 0≤(r ∅:ℝ) := by positivity
    linarith
  | succ q ih =>
    obtain ⟨t,ht,hd⟩ := ih
    by_cases h : r t<H
    · obtain ⟨i,hi,hg⟩ := hgain t h
      refine ⟨insert i t,by rw [Finset.card_insert_of_notMem hi]; omega,?_⟩
      have hstep : (H:ℝ)-r (insert i t)≤(1-μ)*((H:ℝ)-r t) := by nlinarith only [hg]
      calc
        _ ≤ _ := hstep
        _ ≤ (1-μ)*((D:ℝ)*(1-μ)^q) := mul_le_mul_of_nonneg_left hd hp
        _ = _ := by rw [pow_succ]; ring
    · refine ⟨t,by omega,?_⟩
      have h' : (H:ℝ)≤r t := by exact_mod_cast (le_of_not_gt h)
      have hnon : 0≤(D:ℝ)*(1-μ)^(q+1) := by positivity
      linarith

/-- Multiplicity-weighted tail counting, not merely counting irreducible
blocks. The isotypic realization of the actual action is separate. -/
theorem coverage_of_block_tail_count_core
    (I : Type*) [Fintype I] (n bad mult : I → ℕ) (d : ℕ) (b : ℝ)
    (hbad : ∀ i, bad i≤n i) (hd : (∑ i,mult i*n i)=d)
    (hbound : (∑ i,(mult i:ℝ)*bad i)≤2*(d:ℝ)/b^2) :
    (1-2/b^2)*(d:ℝ)≤∑ i,(mult i:ℝ)*(n i-bad i : ℕ) := by
  have hd' : (∑ i,(mult i:ℝ)*n i)=d := by exact_mod_cast hd
  have heq : (∑ i,(mult i:ℝ)*(n i-bad i : ℕ)) =
      (∑ i,(mult i:ℝ)*n i)-(∑ i,(mult i:ℝ)*bad i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (hbad i),mul_sub]
  rw [heq,hd']
  calc
    _ = (d:ℝ) - 2*(d:ℝ)/b^2 := by ring
    _ ≤ _ := sub_le_sub_left hbound _

end Zeta23Arithmetic.Research.Step4Compression.S3

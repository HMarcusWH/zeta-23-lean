import Lean.Elab.Tactic.Omega

/-!
Negative controls for the order of coefficient and scale choices in S34S.04.

These are abstract logical countermodels, not substitutes for the actual
primeError functions and not counterexamples to the S34S supplier target.
Only Lean's standard library is needed; no project arithmetic is imported.
-/

namespace S34SlackQuantifierControls

/-- Two signed observations of the same coefficient. -/
def signedPair (L A : Int) (u : Bool) : Int :=
  if u then L - 2 * A else 2 * A - L

/-- If the coefficient may depend on the scale, the residual can be zero
at every scale, with a nonnegative coefficient at most the fixed cap. -/
theorem coefficient_after_scale (L : Int) (hL : 0 ≤ L) :
    ∀ u : Bool, ∃ A : Int, 0 ≤ A ∧ A ≤ L ∧ L - signedPair L A u ≤ 0 := by
  intro u
  cases u with
  | false =>
      refine ⟨L, hL, Int.le_refl L, ?_⟩
      simp only [signedPair, Bool.false_eq_true, ite_false]
      omega
  | true =>
      refine ⟨0, Int.le_refl 0, hL, ?_⟩
      simp only [signedPair, ite_true]
      omega

/-- Every fixed coefficient has a scale with a nonpositive signed observation.
The assertion holds even without restricting the coefficient interval. -/
theorem signed_selector (L A : Int) :
    ∃ u : Bool, signedPair L A u ≤ 0 := by
  by_cases h : 2 * A ≤ L
  · refine ⟨false, ?_⟩
    simp only [signedPair, Bool.false_eq_true, ite_false]
    omega
  · refine ⟨true, ?_⟩
    simp only [signedPair, ite_true]
    omega

/-- The two residuals add to 2L. No common coefficient makes both at most
q when q < L. This remains false even if the coefficient cap is discarded. -/
theorem no_common_coefficient (L q : Int) (hq : q < L) :
    ¬ ∃ A : Int, ∀ u : Bool, L - signedPair L A u ≤ q := by
  intro ⟨A, hA⟩
  have h0 := hA false
  have h1 := hA true
  simp only [signedPair, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  omega

/-- A positive-bound instance: the first-scale value is 2 and the requested
residual bound is 1. Swapping the quantifiers and adding the signed selector
does not yield a common coefficient or a first-scale upper bound. -/
theorem positive_bound_counterexample :
    (∀ u : Bool, ∃ A : Int, 0 ≤ A ∧ A ≤ 2 ∧
      2 - signedPair 2 A u ≤ 1) ∧
    (∀ A : Int, 0 ≤ A → A ≤ 2 → ∃ u : Bool, signedPair 2 A u ≤ 0) ∧
    (¬ ∃ A : Int, 0 ≤ A ∧ A ≤ 2 ∧
      ∀ u : Bool, 2 - signedPair 2 A u ≤ 1) ∧
    ¬ ((2 : Int) ≤ 1) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro u
    obtain ⟨A, hA0, hA2, hA⟩ := coefficient_after_scale 2 (by decide) u
    exact ⟨A, hA0, hA2, by omega⟩
  · intro A _ _
    exact signed_selector 2 A
  · intro ⟨A, _, _, hA⟩
    exact no_common_coefficient 2 1 (by decide) ⟨A, hA⟩

/-- At each scale, every sufficiently large candidate is suitable. -/
theorem candidates_cofinal_at_each_scale :
    ∀ x : Nat, ∃ B : Nat, ∀ d : Nat, B ≤ d → x ≤ d := by
  intro x
  exact ⟨x, fun _ h => h⟩

/-- No fixed candidate in that family is suitable at all sufficiently late
scales. Thus large populations at each finite scale do not license swapping
the fixed-candidate and eventual-scale quantifiers. -/
theorem no_fixed_eventual_candidate :
    ¬ ∃ d B : Nat, ∀ x : Nat, B ≤ x → x ≤ d := by
  intro ⟨d, B, h⟩
  have hx := h (max B (d + 1)) (Nat.le_max_left _ _)
  have hd := Nat.le_max_right B (d + 1)
  omega

#print axioms coefficient_after_scale
#print axioms signed_selector
#print axioms no_common_coefficient
#print axioms positive_bound_counterexample
#print axioms candidates_cofinal_at_each_scale
#print axioms no_fixed_eventual_candidate

end S34SlackQuantifierControls

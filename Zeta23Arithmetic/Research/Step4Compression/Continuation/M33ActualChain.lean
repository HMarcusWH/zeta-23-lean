import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33ActualArrow
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33TriangleOrdered

/-! M33 actual chain join. The ordered triangle refactor remains attributed;
this module consumes its stronger statement. The new absolute vacuum tail
is explicit, not disguised as an existing arithmetic theorem. Uncompiled. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open ComplexInnerProductSpace Fintype Module
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped InnerProductSpace

namespace Data
variable {P} (D : Data P)

/-- Actual ordered chain Gram on the whole false-triangle base. The scale
retains every normalization scalar; no determinant substitution. -/
lemma m33_actual_chain_gram_candidate :
    ∃ (S : ℕ → End ℂ (D.triBase false)) (K : ℂ),
      (∀ i < D.m, ∀ x y : D.triBase false,
        (D.triangleOrder false (1:D.MFoldTwist) 0 : ℂ)*
          ⟪D.triLift false 1 i 0 (D.triNegEquiv false i x),
            D.triLift false 1 i 0 (D.triNegEquiv false i y)⟫_ℂ = ⟪x,S i y⟫_ℂ) ∧
      ∀ x y : D.triBase false,
        ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
          weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ =
          K * ⟪x,m33OrderedGram S D.m 0 y⟫_ℂ := by
  let h := (D.exists_isTriangle false).choose_spec
  obtain ⟨S,hS⟩ := h.m33_first_gram_family
  obtain ⟨κ,_,hchain⟩ := h.m33_inner_weightedChain_ordered rfl (s:=id) S
    (fun i hi t x y => by simpa using hS i hi t x y) D.m 0 (by simp)
  refine ⟨S 1,κ 1*(D.triangleOrder false 1 0 *
    (D.triangleOrder false 1 1 : ℂ)^D.m/D.triangleOrder false 1 D.m),?_,?_⟩
  · intro i hi x y
    simpa using hS i hi 1 x y
  · intro x y
    simpa [Data.triNegEquiv] using hchain 1 x y

/-- The actual ordered factors with their scalar-relative errors. This
is conditional only on the indicated tail HasSum and the retained source
triangle inputs, not an independent closure of the final isotypic target. -/
lemma m33_actual_chain_factors_candidate (ε : ℝ) (he : 0 ≤ ε)
    (htail : ∀ i < D.m, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ε ∧
      HasSum (fun γ : D.m33ArrowCoset =>
        if γ = D.m33ArrowIdentity then 0 else ‖D.m33ArrowVacuum i γ‖) δ) :
    ∃ (S : ℕ → End ℂ (D.triBase false)) (c : ℕ → ℂ) (K : ℂ),
      (∀ i < D.m, ∀ y : D.triBase false, ‖S i y-c i • y‖ ≤ ‖c i‖*ε*‖y‖) ∧
      ∀ x y : D.triBase false,
        ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
          weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ =
          K * ⟪x,m33OrderedGram S D.m 0 y⟫_ℂ := by
  classical
  obtain ⟨S,K,hS,hchain⟩ := D.m33_actual_chain_gram_candidate
  have H (i : ℕ) : ∃ c : ℂ, i < D.m → ∀ y : D.triBase false,
      ‖S i y-c • y‖ ≤ ‖c‖*ε*‖y‖ := by
    by_cases hi : i < D.m
    · obtain ⟨δ,hδ,hδε,hδsum⟩ := htail i hi
      obtain ⟨c,hc⟩ := D.m33_first_arrow_pairing_candidate i hi δ hδsum
      have hp : ∀ x y : D.triBase false,
          ‖⟪x,S i y⟫_ℂ-c*⟪x,y⟫_ℂ‖ ≤ ‖c‖*δ*‖x‖*‖y‖ := by
        intro x y
        rw [← hS i hi x y]
        exact hc x y
      refine ⟨c,fun _ y => (m33_pairing_to_vector_bound (S i) c δ hδ hp y).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδε (norm_nonneg c)) (norm_nonneg y)
    · exact ⟨0,fun hbad => False.elim (hi hbad)⟩
  choose c hc using H
  exact ⟨S,c,K,fun i hi => hc i hi,hchain⟩

end Data

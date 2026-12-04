import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34ActualTail
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33ActualChain

/-! M34 source composition: no additional absolute-tail premise on the
actual M33 ordered chain. All upstream arithmetic and triangle dependencies
are retained. Candidate only, not compiled or supplier-admitted. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open ComplexInnerProductSpace Fintype Module
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped InnerProductSpace
namespace Data
variable {P} (D : Data P)

/-- The actual ordered factors with their scalar-relative errors at
1/(200*m), obtained by the full candidate local-word construction. -/
lemma m34_actual_chain_factors :
    ∃ (S : ℕ → End ℂ (D.triBase false)) (c : ℕ → ℂ) (K : ℂ),
      (∀ i < D.m, ∀ y : D.triBase false,
        ‖S i y-c i • y‖ ≤ ‖c i‖*(1/(200*(D.m:ℝ)))*‖y‖) ∧
      ∀ x y : D.triBase false,
        ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
          weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ =
          K * ⟪x,m33OrderedGram S D.m 0 y⟫_ℂ := by
  exact D.m33_actual_chain_factors_candidate (1/(200*(D.m:ℝ))) (by positivity)
    (fun i _ => D.m34_actual_arrow_tail i)

end Data

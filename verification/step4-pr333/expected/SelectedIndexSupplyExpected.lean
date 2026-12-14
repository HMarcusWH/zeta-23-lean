import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23.Step4Compression.Common.Displacement

/-!
Independent literal statement of the selected-index hypothesis in the
9 December S34+ assignment. The shared `M48SelectedPrefix` carrier is pinned
to 35de178dbbca5700ec884f368ec7849075a296fe by the focused qualifier.

This fixture was authored after the conditional terminal existed. It is an
independent transcription of the required interface, not a pre-candidate
historical freeze. It deliberately does not refer to the candidate-defined
`M48SelectedIndexSupply` on its expected side. In particular, the scalar
cap is five, the datum precedes the choice, and no separate nonnegativity
conjunct is inserted. This file supplies no proof of the hypothesis.
-/

namespace Step4PR333Expected.SelectedIndex

def Supply : Prop :=
  -- BEGIN SELECTED_INDEX_SUPPLY
  ∀ (P : Parameters) (D : Data P),
    ∃ (w : Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix D)
      (δ : ℝ),
      δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget ∧
        D.IndexLe w.y δ
  -- END SELECTED_INDEX_SUPPLY

def Terminal : Prop := Supply → RiemannHypothesis

end Step4PR333Expected.SelectedIndex

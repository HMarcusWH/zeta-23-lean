import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData
import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

noncomputable section
open Parameters Real
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace R3CentralCompletionExpected

def SelectedFamilyReceipt : Prop :=
  ∀ {P : Parameters} (D : Data P) (chosenPrefix : M48SelectedPrefix D) {index : ℝ},
    0 < D.rowDim →
    index ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget →
    D.IndexLe chosenPrefix.y index →
    let scale := D.logB * D.budget
    let vol := chosenPrefix.n * (D.mainHeight - D.m * D.remainder + scale)
    ∃ completion : M49FixedCompletion D chosenPrefix.n chosenPrefix.y vol index,
      DefectHeightWitness D chosenPrefix.n completion.k chosenPrefix.y vol index (D.b ^ 3 / 8) 0 ∧
      FullQuotientCompletion D chosenPrefix.n completion.k chosenPrefix.y vol index
        (m49Q D completion.k) (m49G D) ∧
      (D.rowDim : ℝ) * (D.mainHeight - 2 * scale) ≤
        vol + 2 * index + m49Q D completion.k + completion.k * m49G D ∧
      (2 * (D.rowDim : ℝ) + chosenPrefix.n) * scale + 2 * index +
        completion.k * (D.b ^ 3 / 8 - D.mainHeight) ≤
          chosenPrefix.n * (D.logB ^ 2 * D.budget)

def SelectedDefectSupply : Prop :=
  M48SelectedIndexSupply → (∀ (P : Parameters) (D : Data P), 0 < D.rowDim) →
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (vol index missingPrice overhead : ℝ),
      DefectHeightWitness D n k rows vol index missingPrice overhead ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + 2 * index + overhead +
        k * (missingPrice - D.mainHeight) ≤ n * (D.logB ^ 2 * D.budget)

def SelectedAggregateSupply : Prop :=
  M48SelectedIndexSupply → (∀ (P : Parameters) (D : Data P), 0 < D.rowDim) →
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (vol index shortPrice quotient gammaPrice : ℝ),
      0 < n ∧ n + k = D.rowDim ∧ LinearIndependent ℂ rows ∧ D.IndexLe rows index ∧
      vol + 2 * index ≤ n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + shortPrice ∧
      FullQuotientCompletion D n k rows vol index quotient gammaPrice ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + shortPrice + quotient +
        k * gammaPrice - k * D.mainHeight ≤ n * (D.logB ^ 2 * D.budget)

end R3CentralCompletionExpected

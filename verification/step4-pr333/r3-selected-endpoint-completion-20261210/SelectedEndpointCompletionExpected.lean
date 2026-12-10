import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

noncomputable section
open Parameters Real
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace R3SelectedEndpointCompletionExpected

def Defect : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (volume index missingPrice overhead : ℝ),
      DefectHeightWitness D n k rows volume index missingPrice overhead ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + 2 * index + overhead +
        k * (missingPrice - D.mainHeight) ≤ n * (D.logB ^ 2 * D.budget)

def Aggregate : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (volume index shortPrice quotient gammaPrice : ℝ),
      0 < n ∧ n + k = D.rowDim ∧ LinearIndependent ℂ rows ∧ D.IndexLe rows index ∧
      volume + 2 * index ≤ n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + shortPrice ∧
      FullQuotientCompletion D n k rows volume index quotient gammaPrice ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + shortPrice + quotient +
        k * gammaPrice - k * D.mainHeight ≤ n * (D.logB ^ 2 * D.budget)

end R3SelectedEndpointCompletionExpected

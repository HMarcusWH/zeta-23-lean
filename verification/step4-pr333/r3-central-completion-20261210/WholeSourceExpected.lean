import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions

noncomputable section
open Finset Module Parameters Real
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace R3CentralCompletionExpected

def UniversalNormalizationAndDiscount : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ normalization : M48Normalization D,
      (∀ p [Fact p.Prime],
        ‖(normalization.q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p) ∧
      ∀ (translates : Finset D.G) (n : ℕ) (rows : Fin n → D.rows),
        (∀ i, rows i ∈ Set.image2 (fun s φ => m48ScaledMap D normalization.q s φ)
          (translates : Set D.G) D.integralRamified) →
        D.IndexLe rows
          ((128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
            translates.card * finrank ℂ D.Column * D.budget)

def UniversalDefectSupply : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (vol index missingPrice overhead : ℝ),
      DefectHeightWitness D n k rows vol index missingPrice overhead ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + 2 * index + overhead +
        k * (missingPrice - D.mainHeight) ≤ n * (D.logB ^ 2 * D.budget)

def UniversalDefectHeight : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (vol index missingPrice overhead : ℝ),
      DefectHeightWitness D n k rows vol index missingPrice overhead

end R3CentralCompletionExpected

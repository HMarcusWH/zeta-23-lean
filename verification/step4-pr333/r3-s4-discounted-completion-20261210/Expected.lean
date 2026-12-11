import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData

noncomputable section
open Finset Module Parameters Real
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace R3S4DiscountedCompletionExpected

def SameFamily : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ N : M48Normalization D,
      (∀ p [Fact p.Prime], ‖(N.q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p) ∧
      (∀ (t : Finset D.G) (n : ℕ) (rows : Fin n → D.rows),
        (∀ i, rows i ∈ Set.image2 (fun s a => m48ScaledMap D N.q s a)
          (t : Set D.G) D.integralRamified) →
        D.IndexLe rows ((128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
          t.card * finrank ℂ D.Column * D.budget)) ∧
      ∃ period : D.MFoldTwist → ℂˣ,
        D.CostsSquares (2 * D.m * D.m) (period 1) ∧
        ∃ (selected : Finset D.G) (basis :
            letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
            M48TaggedBasis (m48ScaledMap D N.q) N.S selected),
          let covolumeBound := basis.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)
          let indexBound := (128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
            basis.used.card * finrank ℂ D.Column * D.budget
          ∃ completion : M49FixedCompletion D basis.n basis.y covolumeBound indexBound,
            completion.period = period ∧
            DefectHeightWitness D basis.n completion.k basis.y covolumeBound indexBound
              (D.b ^ 3 / 4) 0 ∧
            (2 * (D.rowDim : ℝ) + basis.n) * (D.logB * D.budget) + 2 * indexBound +
              completion.k * (D.b ^ 3 / 4 - D.mainHeight) ≤ basis.n * (D.logB ^ 2 * D.budget)

end R3S4DiscountedCompletionExpected

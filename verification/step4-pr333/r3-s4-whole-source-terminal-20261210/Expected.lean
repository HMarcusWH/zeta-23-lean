import Mathlib.NumberTheory.LSeries.RiemannZeta
import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

noncomputable section
open Filter Parameters Real Zeta23Arithmetic.Principal
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace R3S4WholeSourceTerminalExpected

def Height : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (volume index missingPrice overhead : ℝ),
      DefectHeightWitness D n k rows volume index missingPrice overhead

def Budget : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (rows : Fin n → D.rows) (volume index missingPrice overhead : ℝ),
      DefectHeightWitness D n k rows volume index missingPrice overhead ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + 2 * index + overhead +
        k * (missingPrice - D.mainHeight) ≤ n * (D.logB ^ 2 * D.budget)

def Star : Prop :=
  ∀ {P : Parameters} {D : Data P}, D.m * D.remainder ≤ D.logB ^ 2 * D.budget

def Parameter : Prop :=
  ∀ (P : Parameters) {ε : ℝ}, (0 < ε / 6 ∧ ε < 1 / 100) →
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + (2 : ℝ)⁻¹ - 1)

def Principal : Prop :=
  ∀ β : ℝ, 1 / 2 < β → β < 1 → PrincipalWeightedUpper β

def Terminal : Prop := RiemannHypothesis

end R3S4WholeSourceTerminalExpected

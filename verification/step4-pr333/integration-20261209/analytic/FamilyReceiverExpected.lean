import Zeta23Arithmetic.New.Data.Different
import Zeta23.Step4Compression.Weighted.S1.Targets

/-! Supplemental expectation for the actual conditional contour receiver.
The full principal-character exception and the 5/48 decay rate are literal.
No candidate contour proof, power-tail alias, or external proof is imported.
This central-integration fixture is not a historically frozen expectation. -/
noncomputable section
open Filter
open scoped DirichletCharacter
open Zeta23.OPICATerminal.Weighted

namespace Step4IntegrationAnalyticExpected

def PrimeErrorPowerTail : Prop :=
  (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
      _root_.DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (d M : ℕ) [Fact d.Prime] [NeZero M], d % 8 = 7 → M.Coprime d →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |primeError d M x| ≤ C * x ^ (-(5 / 48 : ℝ))

end Step4IntegrationAnalyticExpected

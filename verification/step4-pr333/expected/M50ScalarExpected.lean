import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar M50 contracts from §§4–5 of the written rebase report, with no
proof-body or project imports. -/

namespace M50Expected

def ChooseEpsilon : Prop :=
  ∀ (tolerance growth : ℝ), 0 < tolerance → 0 < growth →
    ∃ loss : ℝ, 0 < loss ∧ loss < 1 / 100 ∧
      6 * loss < tolerance ∧ loss ≤ 1e6 * growth

def CoefficientEnvelope : Prop :=
  ∀ (x loss growth : ℝ), 1 ≤ x → loss ≤ 1e6 * growth →
    x ^ loss ≤ Real.exp (growth * (1e6 * Real.log x))

def Tail : Prop :=
  ∀ x : ℝ, 0 < x →
    Real.exp (-(1e6 * Real.log x) / (2 * 1e6)) = x ^ (-1 / 2 : ℝ)

end M50Expected

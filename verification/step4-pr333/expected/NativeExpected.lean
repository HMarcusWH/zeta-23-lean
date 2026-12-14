import Zeta23.OPICAFollowup.NativeExplicitFormula
import Zeta23.OPICATerminal.DisplacementCore
import Zeta23.CCM.NativeIntegerPrimeSource
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound
import Zeta23.ExceptionalZero.NontrivialZeroConversion

namespace Step4PR333Expected.Native
open Zeta23.OPICAFollowup Zeta23.OPICATerminal Zeta23.CCM
open Zeta23.OPICARound6.PrimeDeficit
noncomputable section

def S500a : Prop := nativeZeroDisplacementSup = displacement

def S500b : Prop :=
  ∀ n : ℕ, nativePrimeCoefficient n =
    ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)

def S500c : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, Real.log 2 ≤ t →
    |Real.exp (-t / 2) * literalG (Real.exp t)| ≤ K * Real.exp (displacement * t)

def I33301 : Prop := displacement = 0 ↔ RiemannHypothesis

end
end Step4PR333Expected.Native

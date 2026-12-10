import Zeta23Arithmetic.New.Endgame.OneSidedCriterion
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Step4PR333Expected.GammaOriginal

def LowerTail : Prop :=
  ∀ᶠ t : ℝ in atTop,
    let k := Nat.ceil (t^2/9)
    let Z := (k.factorial:ℝ)/3^(k+1)
    (exp (2*t)+1)*t^(k+1)/Z≤ exp (-t)/8 ∧
    ∀ H : ℝ→ℝ, Measurable H → (∀ v≥0,|H v|≤ exp (2*t+v)) →
      (∫ v in Ioo 0 t,max 0 (exp (-t)-H v)*(v^k*exp (-3*v)))/Z ≤
        (exp (2*t)+1)*t^(k+1)/Z

def UpperTail : Prop :=
  ∀ᶠ t : ℝ in atTop,
    let k := Nat.ceil (t^2/9)
    let Z := (k.factorial:ℝ)/3^(k+1)
    (exp (2*t)+1)*exp (-t^2)*3^(k+1)≤ exp (-t)/8 ∧
    ∀ H : ℝ→ℝ, Measurable H → (∀ v≥0,|H v|≤ exp (2*t+v)) →
      (∫ v in Ioi (t^2),max 0 (exp (-t)-H v)*(v^k*exp (-3*v)))/Z ≤
        (exp (2*t)+1)*exp (-t^2)*3^(k+1)

end Step4PR333Expected.GammaOriginal

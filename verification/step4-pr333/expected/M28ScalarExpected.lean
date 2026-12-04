import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The four independently stated archived M28 scalar propositions. -/
noncomputable section
open Real Finset InnerProductSpace
open scoped BigOperators
namespace Step4PR333Expected.ContinuationM28

def ColumnCharge : Prop := ∀ {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : ι → V), (∀ i, ‖u i‖≤1) →
    (∑ i, (⟪u i,v i⟫_ℂ).re)≤∑ i, ‖v i‖

def HalfTail : Prop := ∀ (a d t e x : ℝ),
    0<a → 0<d → 0≤t → 0≤e →
    a*(t-Real.sqrt (19*e*d*t)-(1001/1000:ℝ)*e*d)≤x →
    x≤a*(t/2) → t≤81*e*d

def SameFamilyLimits : Prop := ∀ (b ell c d q n : ℝ),
    1000≤b → 0<c → 0<d → c≤2*d → 64≤ell → ell=Real.log b →
    q*c≤(80/19:ℝ)*d*ell+c → (1-104/b^4)*d≤n →
    q≤Real.log (1/(1/b^4))/(c/(2*d)) ∧
    d-103*d/b^4-(1/b^4)*d≤n

def JointTolerance : Prop := ∀ (b ell c d q L H budget : ℝ),
    1000≤b → 0<d → c≤2*d → 64≤ell → 1≤L → 0≤budget →
    L=ell*budget → |H|≤b^3 → q*c≤(80/19:ℝ)*d*ell+c →
    (103*d/b^4+(1/b^4)*d)*max (ell*L+b^3/4-H-L) 0 +
      2*q*c*budget≤d*(ell*L-3*L)

end Step4PR333Expected.ContinuationM28

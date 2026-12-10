import Zeta23Arithmetic.New.Endgame.OneSidedCriterion
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace Step4PR333Expected.GammaSuccessor

def GammaMomentBound (E : ℝ→ℝ) (R t : ℝ) : Prop :=
  (∀ v≥0, |E v|≤t*exp v) ∧ ∀ k : ℕ,
    IntegrableOn (fun v=>v^k*exp (-3*v)*E v) (Ioi 0) ∧
    |∫ v in Ioi 0, v^k*exp (-3*v)*E v|≤(k.factorial:ℝ)*t/R^k

def GammaSignedMean : Prop :=
  ∀ (E E' : ℝ→ℝ) (R t X : ℝ) (k : ℕ), 0<R → 0≤X →
    GammaMomentBound E R t → GammaMomentBound E' R t →
    |∫ v in Ioi 0, v^k*exp (-3*v)*(E v-X*E' v)| /
      ((k.factorial:ℝ)/3^(k+1)) ≤ 3*t*(1+X)*(3/R)^k

def GammaTiltBounds : Prop :=
  ∀ R : ℝ, 3<R → ∀ᶠ t : ℝ in atTop,
    let k := Nat.ceil (t^2/9)
    9≤t ∧ Real.log 3≤t ∧
    6*exp (2*t)*(3/R)^k≤ exp (-t)/4 ∧
    exp (7*t)*(1/2:ℝ)^(k+1)≤ exp (-t)/8 ∧
    exp (3*t-t^2)*3^(k+1)≤ exp (-t)/8

def GWIN06 : Prop :=
  ∀ (E E' : ℝ→ℝ) (r r' : ℂ→ℂ), IsPolar E r → IsPolar E' r' →
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Icc 0 t.exp,
      ∃ u ∈ Icc t (t^2), E u-X*E' u≤(-t).exp

end Step4PR333Expected.GammaSuccessor

import Zeta23.Step4Compression.Native.S5.Targets
import Zeta23.OPICARound6.PrimeDeficit.Source

noncomputable section
open Real Set MeasureTheory
namespace Step4PR333Expected.VolterraComplete
open Zeta23.Step4Compression.Native.S5 Zeta23.OPICARound6.PrimeDeficit

def BoundedAssoc : Prop :=
  ∀ (f g h : ℝ→ℝ),Continuous f → Continuous g → Continuous h →
    (∀ x ≤ 0,g x=0)→∀ s ≥ 0,
      (∫ v in (0:ℝ)..s,f (s-v)*(∫ u in (0:ℝ)..v,g (v-u)*h u))=
      ∫ u in (0:ℝ)..s,(∫ v in (0:ℝ).. (s-u),f (s-u-v)*g v)*h u

def GreenPowers : Prop :=
  ∀ j : ℕ,1 ≤ j →
    Continuous (green j) ∧ (∀ s : ℝ,0 ≤ green j s) ∧
    (∀ s ≤ 0,green j s=0) ∧
    (∀ s ≥ 0,green j s ≤ exp (s/2)*s^(j-1)/((j-1).factorial:ℝ)) ∧
    ∀ k : ℕ,1 ≤ k → ∀ s ≥ 0,
      green (j+k) s=∫ u in (0:ℝ)..s,green j (s-u)*green k u

def LocalTransport : Prop :=
  ∀ (j : ℕ) (X : ℝ),2 ≤ j → admissibleX X →
    ∃ B₁ Bⱼ : ℝ→ℝ,background 1 B₁ ∧ background j Bⱼ ∧
      ∀ t∈Icc (log (firstScale X)) (log X),
        localRamp 1 X t-B₁ t=exp (-t/2)*literalG (exp t) ∧
        localRamp j X t=(∫ u in log (firstScale X)..t,
          green (j-1) (t-u)*localRamp 1 X u) ∧
        Bⱼ t=(∫ u in log (firstScale X)..t,green (j-1) (t-u)*B₁ u) ∧
        localRamp j X t-Bⱼ t=(∫ u in log (firstScale X)..t,
          green (j-1) (t-u)*(exp (-u/2)*literalG (exp u)))

end Step4PR333Expected.VolterraComplete

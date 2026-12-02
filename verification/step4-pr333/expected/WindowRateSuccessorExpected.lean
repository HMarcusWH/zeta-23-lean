import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.OPICAFollowup.NativeSourceFamily
import Zeta23.OPICARound6.PrimeDeficit.Source
import Zeta23.OPICATerminal.DisplacementCore

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open Zeta23.OPICAFollowup Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Native.S5 Zeta23.Step4Compression.Native.S5Prefix
namespace Step4PR333Expected.WindowRateSuccessor

def S502c : Prop :=
  ∀ C : ℝ, 1<C →
    Tendsto (fun T : ℝ=> log (1+(∫ t in Icc (T-C*log T) T,
      |exp (-t/2)*literalG (exp t)|))/T) atTop
      (𝓝 Zeta23.OPICATerminal.displacement)

def S503d : Prop :=
  ∀ (X : ℝ) (B : ℝ→ℝ), admissibleX X → background 1 B →
    (∫ t in Icc (log (firstScale X)) (log X), |localRamp 1 X t-B t|) =
      ∫ x in Icc (firstScale X) X,
        |(∑ n ∈ Finset.Icc 1 (Nat.floor x),
          if firstScale X<(n:ℝ) then ArithmeticFunction.vonMangoldt n*(x/n-1) else 0)
          -sqrt x*B (log x)|/(sqrt x*x)

def QuadPrice (j : ℕ) (α X : ℝ) : ℝ :=
  (log X-log (firstScale X))*green j (log X-log (firstScale X))*
    sqrt (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),(log (k:ℝ))^2/k)

def S5P04 : Prop :=
  ∀ (j : ℕ) (α : ℝ), 1 ≤ j → 0<α → α<1 →
    (∀ X : ℝ, admissibleX X →
      longQuotient j α X ≤ QuadPrice j α X*sqrt (prefixQuad α X)) ∧
    Tendsto (fun X=>log (1+QuadPrice j α X)/log X) atTop (𝓝 0)

def N01 : Prop :=
  let g0 : ℝ→ℝ := fun v=>if 0<v then v^(-1/2:ℝ)*sourceOrderFamily 0 (-log v) else 0
  let g1 : ℝ→ℝ := fun v=>log v*g0 v
  (∫ v : ℝ,g0 v)=0 ∧ (∫ v : ℝ,g1 v)=0

end Step4PR333Expected.WindowRateSuccessor

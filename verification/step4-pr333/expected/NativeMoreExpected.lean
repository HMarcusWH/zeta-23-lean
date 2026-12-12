import Zeta23.Step4Compression.Native.S5Prefix.Targets
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
open Zeta23.OPICATerminal Zeta23.Step4Compression.Native.S5
namespace Step4PR333Expected.NativeMore

def QuotientLipschitz : Prop :=
  ∀ (j : ℕ) (X : ℝ) (f g B₀ e : ℝ→ℝ),
    IntegrableOn f (Icc (log (firstScale X)) (log X)) →
    IntegrableOn g (Icc (log (firstScale X)) (log X)) →
    IntegrableOn e (Icc (log (firstScale X)) (log X)) →
    background j B₀ → (∀ t, f t=g t+B₀ t+e t) →
    |quotientL1 j X f-quotientL1 j X g| ≤
      ∫ t in Icc (log (firstScale X)) (log X), |e t|

def GreenMonotonicity : Prop :=
  ∀ j : ℕ, 1 ≤ j → Continuous (green j) ∧ green j 0=0 ∧
    (∀ s : ℝ, 0 ≤ green j s) ∧ Monotone (green j)

def GreenBound : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ s ≥ 0,
    green j s ≤ exp (s/2)*s^(j-1)/((j-1).factorial:ℝ)

def S502b : Prop :=
  ∀ (A E L U : ℝ→ℝ) (a : ℝ), 0 ≤ a →
    (∀ᶠ T : ℝ in atTop, 0 ≤ A T ∧ 0 ≤ E T ∧ 0 ≤ L T ∧ 0 ≤ U T ∧
      E T ≤ L T*(A T)^2 ∧ A T ≤ exp (a*T)*U T) →
    Tendsto (fun T=>log (1+L T)/T) atTop (𝓝 0) →
    Tendsto (fun T=>log (1+U T)/T) atTop (𝓝 0) →
    Tendsto (fun T=>log (1+E T)/(2*T)) atTop (𝓝 a) →
    Tendsto (fun T=>log (1+A T)/T) atTop (𝓝 a)

end Step4PR333Expected.NativeMore

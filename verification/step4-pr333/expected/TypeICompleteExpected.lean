import Zeta23.Step4Compression.Native.S5.SamplingDefinitions
import Zeta23.Step4Compression.Native.S5Prefix.Targets

noncomputable section
open Real Set Filter MeasureTheory
open scoped BigOperators Topology
namespace Step4PR333Expected.TypeIComplete
open Zeta23.Step4Compression.Native.S5 Zeta23.Step4Compression.Native.S5Prefix

def errorPrice (j : ℕ) (α C X : ℝ) : ℝ :=
  C*(1+log X)*(log X-log (firstScale X))*firstScale X^(1/2-2*(j:ℝ)*α)

def SmallStandard : Prop :=
  ∀ j : ℕ,1≤j → ∃ C : ℝ,0≤C ∧ ∀ X : ℝ,admissibleX X →
    ∃ B : ℝ→ℝ,background j B ∧
      ∀ t∈Icc (log (firstScale X)) (log X),
        |localRamp j X t-longMobius j (standardAlpha j) X t-B t|≤
          C*(1+log X)*(cutoff (standardAlpha j) X:ℝ)^(2*j)*
            firstScale X^(1/2-2*(j:ℝ)) ∧
        C*(1+log X)*(cutoff (standardAlpha j) X:ℝ)^(2*j)*
            firstScale X^(1/2-2*(j:ℝ))≤C*(1+log X)

def ArbitraryTypeI : Prop :=
  ∀ (j : ℕ) (α : ℝ),1≤j → 0<α → α<1 →
    ∃ C : ℝ,0≤C ∧
      (∀ X : ℝ,admissibleX X →
        0≤errorPrice j α C X ∧
        |localQuotient j X-longQuotient j α X|≤errorPrice j α C X) ∧
      ∀ ε>0, ∀ᶠ X : ℝ in atTop,
        log (1+errorPrice j α C X)/log X≤ max 0 (1/2-2*(j:ℝ)*α)+ε

def StandardRate : Prop :=
  ∀ j : ℕ,1≤j →
    Tendsto (fun X : ℝ=>log (1+longStandard j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement)

def AbsoluteReceiver : Prop :=
  ∀ j : ℕ,1≤j → S5Abs j → RiemannHypothesis

def ContractionReceiver : Prop :=
  ∀ (j : ℕ) (θ : ℝ),1≤j → 0≤θ → θ<1 →
    S5Contract j θ → RiemannHypothesis

def QuadReceiver : Prop :=
  ∀ (j : ℕ) (θ : ℝ),1≤j → 0≤θ → θ<1 →
    quadContraction j θ → RiemannHypothesis

def StrictSlack : Prop :=
  ∀ (j : ℕ) (α : ℝ),1≤j → 0<α → α<1 →
    max 0 (1/2-2*(j:ℝ)*α)<Zeta23.OPICATerminal.displacement →
    ∃ C : ℝ,0≤C ∧
      (∀ X : ℝ,admissibleX X →
        |localQuotient j X-longQuotient j α X|≤errorPrice j α C X) ∧
      Tendsto (fun X=>errorPrice j α C X/localQuotient j X) atTop (𝓝 0) ∧
      Tendsto (fun X=>log (1+longQuotient j α X)/log X) atTop
        (𝓝 Zeta23.OPICATerminal.displacement)

def MaxTradeoff : Prop :=
  ∀ (j : ℕ) (α b : ℝ),1≤j → 0<α → α<1 →
    (∀ ε>0,∀ B : ℝ,∃ X≥B,admissibleX X ∧
      log (1+prefixMaxAll α X)/log X≤b+ε) →
    Zeta23.OPICATerminal.displacement≤ max (max 0 (1/2-2*(j:ℝ)*α)) (b+α/2)

def AllAlphaConfinement : Prop :=
  ∀ (j : ℕ) (θ : ℝ),1≤j → 0≤θ → θ<1 →
    (∀ α : ℝ,0<α → α<1 → maxContraction α θ) →
    Zeta23.OPICATerminal.displacement≤1/(2*(1+4*(j:ℝ)*(1-θ)))

def MaxStandardReceiver : Prop :=
  ∀ θ : ℝ,0≤θ → θ<1 →
    (∀ J : ℕ,∃ j : ℕ,max 1 J≤j ∧ maxContraction (standardAlpha j) θ) →
    RiemannHypothesis

def MaxAllAlphaReceiver : Prop :=
  ∀ θ : ℝ,0≤θ → θ<1 →
    (∀ J : ℕ,∃ j : ℕ,max 1 J≤j ∧
      ∀ α : ℝ,0<α → α<1 → maxContraction α θ) →
    RiemannHypothesis

end Step4PR333Expected.TypeIComplete

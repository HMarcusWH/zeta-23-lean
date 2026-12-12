import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.OPICAFollowup.NativeSourceFamily
import Zeta23.OPICARound6.PrimeDeficit.Source
import Zeta23.OPICATerminal.DisplacementCore

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open Zeta23.Step4Compression.Native.S5
open Zeta23.OPICAFollowup Zeta23.CCM Zeta23.OPICARound6.PrimeDeficit
namespace Step4PR333Expected.LocalPrimitive

def FirstBackground : Prop :=
  ∀ X : ℝ, admissibleX X →
    ∃ B : ℝ → ℝ, background 1 B ∧
      ∀ t ∈ Icc (log (firstScale X)) (log X),
        localRamp 1 X t - B t = exp (-t/2)*literalG (exp t)

def SuccessorTransport : Prop :=
  ∀ (j : ℕ) (X t : ℝ), 1 ≤ j → admissibleX X →
    t∈Icc (log (firstScale X)) (log X) →
    localRamp (j+1) X t =
      ∫ u in log (firstScale X)..t,
        green 1 (t-u)*localRamp j X u

def DirectTransport : Prop :=
  ∀ (j : ℕ) (X t : ℝ), 1 ≤ j → admissibleX X →
    t∈Icc (log (firstScale X)) (log X) →
    localRamp (j+1) X t =
      ∫ u in log (firstScale X)..t,
        green j (t-u)*localRamp 1 X u

def BackgroundPrimitive : Prop :=
  ∀ (j : ℕ) (U : ℝ) (B : ℝ→ℝ), background j B →
    ∃ C : ℝ→ℝ, background (j+1) C ∧
      ∀ t ≥ U, C t=∫ u in U..t, green 1 (t-u)*B u

def S504b : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (X : ℝ), admissibleX X →
      let T := log X
      let w := T-log (firstScale X)
      localQuotient 1 X ≤ K*w*exp (Zeta23.OPICATerminal.displacement*T) ∧
      ∀ j : ℕ, 2 ≤ j →
        localQuotient j X ≤ K*exp (Zeta23.OPICATerminal.displacement*T)*
          exp (w/2)*w^j/((j-1).factorial:ℝ)

def LocalObservation : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    ∃ M : ℝ, 0<M ∧
      ∀ X t : ℝ, admissibleX X →
        log (firstScale X) ≤ t-UniversalSinc.fixedScale →
        t+UniversalSinc.fixedScale ≤ log X →
        |primeFieldFamily 0 t| ≤ M*localQuotient j X

def S504c : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    Tendsto (fun X : ℝ=>log (1+localQuotient j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement)

def S504d : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (RiemannHypothesis ↔
      ∀ ε>0, ∀ B : ℝ, ∃ X ≥ B, admissibleX X ∧ localQuotient j X ≤ X^ε)

def S504dLog : Prop :=
  RiemannHypothesis ↔
    ∀ B : ℝ, ∃ X ≥ B, admissibleX X ∧ localQuotient 1 X ≤ log X

end Step4PR333Expected.LocalPrimitive

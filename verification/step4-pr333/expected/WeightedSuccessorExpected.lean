import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets
import Zeta23.ExceptionalZero.NontrivialZeroConversion

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BigOperators
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1
open Zeta23Arithmetic.Principal
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Step4PR333Expected.WeightedSuccessor

def S101 : Prop :=
  ∀ b T : ℝ, 1/2 < b → 0 ≤ T → PowerSavingCount (Bad b T)

def S102 : Prop :=
  ∀ G : Set Nat.Primes, MassInf G → CountRich G

def S104 : Prop :=
  ∀ (G : Set Nat.Primes) (b T : ℝ), (∀ d ∈ G, AllowedPrime d) →
    CountRich G → 1/2 < b → 0 ≤ T →
    ∃ d ∈ G, TwistsAvoid d b T

def S105 : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → CountRich {d | Good κ d} → displacement ≤ κ/3

def S106 : Prop :=
  countRich_good_supplier_target → RiemannHypothesis

def S107 : Prop :=
  ∀ κ : ℕ → ℝ, (∀ i, 0 < κ i) → Tendsto κ atTop (𝓝 0) →
    (∀ i, CountRich {d | Good (κ i) d}) → RiemannHypothesis

def S108 : Prop :=
  ∀ p L κ : ℝ, 1 ≤ p → 1 < L → 0 ≤ κ →
    CountRich {d | GeneralGood p L κ d} → displacement ≤ κ/(p*L)

def I33302Window : Prop :=
  ∀ d : Nat.Primes, AllowedPrime d → ∀ Y s C : ℝ,
    2 ≤ Y → 0 < s → 0 ≤ C →
    (∀ x ∈ Icc Y (Y^(3/2:ℝ)), primeError (d:ℕ) 18480 x ≤ C*x^(s-1/2)) →
    weightedEnergy d Y ≤ C^2*(Y^(3*s)-Y^(2*s))/(2*s) ∧
    C^2*(Y^(3*s)-Y^(2*s))/(2*s) ≤ C^2/(2*s)*Y^(3*s)

def I33304 : Prop :=
  (∀ β : ℝ, 1/2 < β → β < 1 → PrincipalWeightedUpper β) → RiemannHypothesis

def I33305Old : Prop :=
  ParameterUpper → ∀ β : ℝ, 1/2 < β → β < 1 → PrincipalWeightedUpper β

def S34S03 : Prop :=
  ∀ (R : ℝ → ℝ) (C ε σ η : ℝ), 0 ≤ C → 0 < ε → ε < 1/100 →
    0 ≤ σ → 0 < η → 6*ε+σ < η →
    (∀ᶠ x : ℝ in atTop, R x ≤ C*x^(-1/2+6*ε+σ)+x^(-10^6:ℝ)) →
    ∀ᶠ x : ℝ in atTop, R x ≤ x^(-1/2+η)

def S34S06 : Prop :=
  ∀ (d : Nat.Primes) (s C : ℝ), AllowedPrime d → 0 < s → 0 < C →
    (∀ᶠ t : ℝ in atTop, ∀ A ∈ Icc 0 t.exp,
      ∃ u ∈ Icc t (t^2),
        primeError (d:ℕ) 18480 u.exp-A*primeError (d:ℕ) 1 u.exp ≤ (-t).exp) →
    (∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ ∀ x ∈ Icc Y (Y^(3/2:ℝ)),
      Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_residual d 18480 s C x) →
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      weightedEnergy d Y ≤ (C+1)^2/(2*s)*Y^(3*s)

def ExactShortFromEnough : Prop :=
  ∀ (P : Parameters) (D : Data P), ExactEnough D → ExactShort D

def ExactStar : Prop :=
  ∀ (P : Parameters) (D : Data P), 0 < D.rowDim → ExactShort D → ExactLong D → StarBound D

def StarToPrimeUpper : Prop := SignedSelector → StarSupply → ParameterUpper

def I333S3Enough : Prop :=
  (∀ (P : Parameters) (D : Data P), ExactEnough D) → RiemannHypothesis

def I333S34PlusExact : Prop := ExactCovolumeSupplier → RiemannHypothesis

-- Conditional at the actual height-certificate interface; a full
-- quotient-completion/source receipt must still construct these predicates.
def I333S34PlusAgg : Prop := AggregateSupplier → RiemannHypothesis

def I333S4 : Prop := DefectSupplier → RiemannHypothesis

def I333S4Q : Prop := QuotientSupplier → RiemannHypothesis

def S34S07Retained : Prop :=
  Zeta23Arithmetic.Research.Step4Compression.S34Slack.independent_slack_or_balanced_supplier_balanced_windows_target →
    RiemannHypothesis

end Step4PR333Expected.WeightedSuccessor

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26RebaseDefinitions
import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions
import Zeta23.Step4Compression.Weighted.S2.Targets

/-! Proposed independent statement-source challenges. These use only the
source predicates and M26 definitions. Not frozen/elaborated type digests. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.ContinuationM26

def ValidWindow : Prop := ∀ (P : Parameters) (D : Data P),
  0<D.logX → (1e6*D.logX)^2≤D.logX₁ →
  ∀ u : ℝ, u∈Icc (1e6*D.logX) ((1e6*D.logX)^2) → ValidRebase D u

def FirstScaleExists : Prop := ∀ (P : Parameters) (ε : ℝ),
  0<ε → ε<1/100 → ∀ᶠ x : ℝ in atTop, UniformFirstScale P ε x

def RelaxedAtScaleOfFull : Prop := ∀ (P : Parameters) (ε : ℝ),
  0<ε → ε<1/100 → FullAggregateSupplier →
    ∀ᶠ x : ℝ in atTop, RelaxedAtScale P ε 0 x

def RelaxedPowerOfFull : Prop := FullAggregateSupplier →
  independent_slack_or_balanced_supplier_relaxed_power_target

def PaidResidual : Prop := ∀ (P : Parameters) (D : Data P) (ε : ℝ),
  D.logB=D.x^ε → (towerDeg D.s:ℝ)/D.logB≤#D.thick → 0<(#D.thick:ℝ) →
  D.m*D.remainder≤12*(D.logB*D.budget) →
  primeError P.d P.N₀ D.x-primeError P.d P.N₀ D.x₁+
    (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁≤
      (12*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε)

def BalancedAtEpsilon : Prop := TwelveRemainderSupply → ∀ (P : Parameters) (ε : ℝ),
  0<ε → ε<1/100 → ∀ᶠ x : ℝ in atTop, 2≤x ∧ balancedResidualAt
    (primeError P.d P.N₀) (primeError P.d 1) (12*(P.N₀.totient:ℝ)) (5*ε) x

def UpperAtEpsilon : Prop := SignedSelector → TwelveRemainderSupply →
  ∀ (P : Parameters) (ε : ℝ), 0<ε → ε<1/100 →
  ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤
    (12*(P.N₀.totient:ℝ))*x^(-1/2+5*ε)+x^(-10^6:ℝ)

def ParameterBalancedOfTwelve : Prop := TwelveRemainderSupply → ParameterBalanced

def ParameterTolerance : Prop := SignedSelector → ParameterBalanced →
  ∀ (P : Parameters) (η : ℝ), 0<η →
  ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤x^(-1/2+η)

def AllowedMass : Prop := MassInf {d | AllowedPrime d}

def AllowedRich : Prop := CountRich {d | AllowedPrime d}

def RichMono : Prop := ∀ {A B : Set Nat.Primes}, A⊆B → CountRich A → CountRich B

def AllowedToleranceOfBalanced : Prop := SignedSelector → ParameterBalanced → AllowedToleranceUpper

def BalancedGoodOfParameterBalanced : Prop := ParameterBalanced →
  ∀ d : Nat.Primes, AllowedPrime d → ∀ s : ℝ, 0<s → balancedGood s d

def BalancedSupplier : Prop := ParameterBalanced →
  independent_slack_or_balanced_supplier_balanced_windows_target

def GoodOfTolerance : Prop := AllowedToleranceUpper →
  ∀ d : Nat.Primes, AllowedPrime d → ∀ κ : ℝ, 0<κ → Good κ d

def GoodSupplier : Prop := AllowedToleranceUpper → countRich_good_supplier_target

def NullSequence : Prop := countRich_good_supplier_target → countRich_good_supplier_null_sequence_target

def SelectedCofinal : Prop := countRich_good_supplier_target → selected_prime_cofinal_supplier_target

def SelectedPointwise : Prop := AllowedToleranceUpper → selected_prime_pointwise_supplier_target

def Downstream : Prop := SignedSelector → TwelveRemainderSupply →
  independent_slack_or_balanced_supplier_balanced_windows_target ∧
  countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
  selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

def AttributedDownstream : Prop := SignedSelector →
  independent_slack_or_balanced_supplier_relaxed_power_target ∧
  independent_slack_or_balanced_supplier_balanced_windows_target ∧
  countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
  selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

end Step4PR333Expected.ContinuationM26

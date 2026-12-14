import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Exact statements for the quotient, same-receipt rates and conditional selector adapters. -/

noncomputable section
open Real Set Filter Finset Module Parameters Matrix LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M50TaggedSelector

def SchurPrice : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n y V δ) σ,
    let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ w.z)) (fun _ => σ)
    let A := F.toBlocks₁₁
    let B := F.toBlocks₁₂
    let C := F.toBlocks₂₂
    A.det ≠ 0 → ‖(C - Bᴴ * A⁻¹ * B).det‖ ≤ exp (m49Q D w.k)

def QuotientReceipt : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n y V δ),
    FullQuotientCompletion D n w.k y V δ (m49Q D w.k) (m49G D)

def TaggedWide : Prop :=
  M50TaggedSupply → ∀ (P : Parameters) (ε : ℝ), 0 < ε → ε < 1/100 →
    ∀ᶠ x : ℝ in atTop, M50WideTaggedScale P ε x

def ExactBudget : Prop :=
  ∀ (P : Parameters) (D : Data P) (r : M49TaggedReceipt D),
    (2 * (D.rowDim : ℝ) + r.prefix.w.basis.n) * (D.logB * D.budget) +
      2 * m49PrefixDelta D r.prefix + m49Q D r.completion.k +
      (r.completion.k : ℝ) * m49G D - (r.completion.k : ℝ) * D.mainHeight ≤
      (23/2 : ℝ) * (r.prefix.w.basis.n : ℝ) * (D.logB * D.budget)

def AggregateOfTagged : Prop :=
  ∀ (P : Parameters) (D : Data P), M49TaggedReceipt D →
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ J Q g : ℝ),
      0 < n ∧ n + k = D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      V + 2 * δ ≤ n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + J ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      (2 * (D.rowDim : ℝ) + n) * (D.logB * D.budget) + J + Q + k * g - k * D.mainHeight ≤
        n * (D.logB^2 * D.budget)

def FullOfTagged : Prop :=
  M50TaggedSupply → FullAggregateSupplier

def RelaxedPower : Prop :=
  M50TaggedSupply → independent_slack_or_balanced_supplier_relaxed_power_target

def TaggedRate : Prop :=
  ∀ (P : Parameters) (D : Data P), M49TaggedReceipt D →
    ∀ (ε : ℝ), D.logB = D.x^ε → (towerDeg D.s : ℝ) / D.logB ≤ #D.thick →
      0 < (#D.thick : ℝ) →
      primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁ +
        ((towerDeg D.s : ℝ) / #D.thick) * primeError P.d 1 D.x₁ ≤
        ((23/2 : ℝ) * (P.N₀.totient : ℝ)) * D.x^(-1/2 + 5 * ε)

def WideRates : Prop :=
  M50TaggedSupply → ∀ (P : Parameters) (ε : ℝ), 0 < ε → ε < 1/100 →
    ∀ᶠ x : ℝ in atTop, M50WideRateAt P ε x

def RestrictedOfSigned : Prop := SignedSelector → M50RestrictedSelector

def SelectorAtOfRestricted : Prop :=
  ∀ (P : Parameters) (ε α : ℝ), 0 < ε → ε < 1/100 → ε ≤ 1e6 * α →
    (∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp (α * T)),
       ∃ u ∈ Icc T (T^2),
         primeError P.d P.N₀ (exp u) - A * primeError P.d 1 (exp u) ≤
           exp (-T / (2 * 1e6))) →
    M50SelectorAt P ε

def ScheduleOfRestricted : Prop := M50RestrictedSelector → M50SelectorSchedule

def ScheduleOfAllWide : Prop :=
  (∀ (P : Parameters) (ε : ℝ), 0 < ε → ε < 1/100 → M50SelectorAt P ε) → M50SelectorSchedule

def UpperAtEpsilon : Prop :=
  M50TaggedSupply → ∀ (P : Parameters) (ε : ℝ), 0 < ε → ε < 1/100 → M50SelectorAt P ε →
    ∀ᶠ x : ℝ in atTop,
      primeError P.d P.N₀ x ≤
        ((23/2 : ℝ) * (P.N₀.totient : ℝ)) * x^(-1/2 + 5 * ε) + x^(-1/2 : ℝ)

def ParameterTolerance : Prop :=
  M50TaggedSupply → M50SelectorSchedule → ∀ (P : Parameters) (η : ℝ), 0 < η →
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x ≤ x^(-1/2 + η)

end Step4PR333Expected.M50TaggedSelector

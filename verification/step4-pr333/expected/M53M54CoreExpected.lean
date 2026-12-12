import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Statement-only interfaces for the finite linear algebra and scalar
estimates in the M53 and M54 reports. The interfaces use only Mathlib. -/

noncomputable section

open Matrix Real Submodule

namespace M53M54CoreExpected

def DualTestsSeparate : Prop :=
  ∀ {I J : Type*} [Fintype I] [Fintype J] (pairing : Matrix J I ℂ)
    (leftInverse : Matrix I J ℂ) (scale : ℂ), scale ≠ 0 →
    (∀ v : I → ℂ, leftInverse *ᵥ (pairing *ᵥ v) = scale • v) →
    ∀ w : I → ℂ, (∀ test : J → ℂ, test ⬝ᵥ (pairing *ᵥ w) = 0) → w = 0

def NormalizeCoefficient : Prop :=
  ∀ (coeff period c c₀ twist dimension hook denominator : ℂ),
    c ≠ 0 → c₀ ≠ 0 → twist ≠ 0 → dimension ≠ 0 →
    coeff = dimension * (twist / c) * period →
    (c / c₀) * (hook * denominator * c₀ / (twist * dimension)) * coeff =
      hook * denominator * period

def ScaleComplement : Prop :=
  ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] {n k : ℕ}
    (firstRows : Fin n → W) (complement : Fin k → W) (scale : ℂ), scale ≠ 0 →
    LinearIndependent ℂ (Sum.elim firstRows complement) →
    LinearIndependent ℂ (Sum.elim firstRows (fun i => scale • complement i))

def MapSpanningFamily : Prop :=
  ∀ {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (f : U →ₗ[ℂ] W) (family : Set U),
    span ℂ family = ⊤ → f.range = ⊤ → span ℂ (f '' family) = ⊤

def AppendEmpty : Prop :=
  ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (firstRows : Fin n → W) (empty : Fin 0 → W),
    LinearIndependent ℂ firstRows → LinearIndependent ℂ (Sum.elim firstRows empty)

def EmptyFromQuarticBound : Prop :=
  ∀ (scale dimension : ℝ) (gap : ℕ), 0 ≤ scale →
    104 * dimension < scale ^ 4 → (gap : ℝ) * scale ^ 4 ≤ 104 * dimension →
    gap = 0

def SquareBound : Prop :=
  ∀ (size bound : ℝ), 0 ≤ size → 0 ≤ bound →
    size ≤ bound * sqrt size → size ≤ bound ^ 2

def EndPeriodBound : Prop :=
  ∀ (size hook denominator gap price : ℝ),
    0 ≤ size → 0 ≤ hook → 0 ≤ denominator → hook ≤ exp gap →
    denominator ≤ exp gap → size ≤ hook * denominator * exp price *
      exp (gap / 2) * sqrt size → size ≤ exp (2 * price + 5 * gap)

def LogHookBound : Prop :=
  ∀ (x b logLevel rank hook : ℝ),
    2 ≤ x → 0 ≤ b → 0 ≤ logLevel → logLevel ≤ b → 0 ≤ rank →
    rank ≤ 729 * b * x ^ 20 → log rank ≤ 2 * logLevel →
    log hook ≤ 3 * rank * log rank → log hook ≤ x ^ 99 * b ^ 2

def ThreefoldPrice : Prop :=
  ∀ (x b : ℝ), 2 ≤ x →
    2 * (x ^ 200 * b ^ 2) + 5 * (x ^ 99 * b ^ 2) ≤ 3 * x ^ 200 * b ^ 2

def FourfoldPrice : Prop :=
  ∀ (x b surcharge : ℝ), 2 ≤ x → 1000 ≤ b → surcharge ≤ 240 * b →
    x ^ 99 + 3 * x ^ 200 * b ^ 2 + surcharge ≤ 4 * x ^ 200 * b ^ 2

def SubcubicPrice : Prop :=
  ∀ (x b : ℝ), 0 ≤ x → 256 ≤ b → x ^ 400 ≤ sqrt b →
    4 * x ^ 200 * b ^ 2 ≤ b ^ 2 * sqrt b

def CancelLevelIndex : Prop :=
  ∀ (dimension index coeff twist c period : ℂ), dimension ≠ 0 → index ≠ 0 →
    index * ((dimension * index)⁻¹ * coeff) = twist * (period / c) →
    coeff = dimension * (twist / c) * period

def IntegerBilinearTransport : Prop :=
  ∀ {I J : Type*} [Fintype I] [Fintype J] (pairing : Matrix J I ℤ)
    (embedding : ℂ ≃+* ℂ) (test : J → ℂ) (w : I → ℂ),
    embedding (test ⬝ᵥ (pairing.map (↑) *ᵥ w)) =
      (embedding ∘ test) ⬝ᵥ (pairing.map (↑) *ᵥ (embedding ∘ w))

def IntegerHookPayment : Prop :=
  ∀ (rank : ℕ) (hook x b : ℝ),
    0 < rank → 2 ≤ x → 0 < b → hook ≤ (((rank : ℝ) ^ rank) ^ 3) →
    (rank : ℝ) ≤ b * x ^ 21 → log (rank : ℝ) ≤ 2 * b →
    hook ≤ exp (x ^ 99 * b ^ 2)

def PayDualSelfTest : Prop :=
  ∀ (size hook denominator gap price evaluation : ℝ),
    0 ≤ size → 0 ≤ hook → 0 ≤ denominator → hook ≤ exp gap →
    denominator ≤ exp gap → size = hook * denominator * evaluation →
    evaluation ≤ exp price * sqrt size * exp (gap / 2) →
    size ≤ exp (2 * price + 5 * gap)

def ClockPayment : Prop :=
  ∀ (logX logB : ℝ), 2 ≤ exp logX →
    (1000000000000 : ℝ) * logX ≤ logB →
    4 * (exp logX) ^ 200 * (exp logB) ^ 2 ≤
      (exp logB) ^ 2 * exp ((202 / 1000000000000 : ℝ) * logB)

end M53M54CoreExpected

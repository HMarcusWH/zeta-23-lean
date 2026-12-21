import Zeta23.Step4Compression.Native.TensorComparison.Digits.BitPolynomial
import Zeta23.Step4Compression.Native.TensorComparison.Pressure.DworkFinite

/- Independent consumer of the universal finite identities, transcribed from
   the frozen TENSOR_CONTRACTS.md. All orders and all commutative rings are
   quantified; this must not degrade to a finite test or characteristic-zero
   identity. Pressure/certificate soundness is not supplied by these roots. -/

open scoped BigOperators
open Zeta23.Step4Compression.Native.TensorComparison.Digits
open Zeta23.Step4Compression.Native.TensorComparison.Pressure

namespace Round8ContinuationBitDworkExpected

variable {R : Type*} [CommRing R]

example (k : ℕ) (x : R) : bitFactor k x =
    ∑ u ∈ Finset.range (2 * k), if k ≤ u then
      (Nat.choose (2 * k - 1) u : R) * x ^ (u - k) *
        (1 - x) ^ (2 * k - 1 - u) else 0 := rfl

def E_zero : Prop := ∀ (k : ℕ) (x : R),
  bitPolynomial k x = x ^ k * bitFactor k x
example : E_zero (R := R) := bitPolynomial_zero_factor

def E_complement : Prop := ∀ (k : ℕ), 0 < k → ∀ x : R,
  bitPolynomial k x + bitPolynomial k (1 - x) = 1
example : E_complement (R := R) := bitPolynomial_complement

def E_one : Prop := ∀ (k : ℕ), 0 < k → ∀ x : R,
  bitPolynomial k x - 1 = -(1 - x) ^ k * bitFactor k (1 - x)
example : E_one (R := R) := bitPolynomial_one_factor

def E_idempotent : Prop := ∀ (k : ℕ), 0 < k → ∀ M Y : R, M ^ 2 = M →
  bitPolynomial k (M + Y) = M + (1 - M) * bitPolynomial k Y - M * bitPolynomial k (-Y)
example : E_idempotent (R := R) := bitPolynomial_idempotent_expansion

def E_flat : Prop := ∀ (k : ℕ), 0 < k → ∀ M Y : R, M ^ 2 = M →
  bitPolynomial k (M + Y) - M =
    Y ^ k * ((1 - M) * bitFactor k Y - (-1) ^ k * M * bitFactor k (-Y))
example : E_flat (R := R) := bitPolynomial_idempotent_flatness

def E_dwork_identity : Prop := ∀ (p : R) (n : ℕ),
  p ^ (n + 2) - 1 - ((n + 2 : ℕ) : R) * (p - 1) - p ^ n * (p - 1) ^ 2 =
    (p - 1) * ∑ i ∈ Finset.range n, ((2 * p - 1) * p ^ i - 1)
example : E_dwork_identity (R := R) := dwork_remainder_sum

def E_dwork_nonnegative : Prop := ∀ (p : ℝ), 2 ≤ p → ∀ n : ℕ,
  0 ≤ p ^ (n + 2) - 1 - ((n + 2 : ℕ) : ℝ) * (p - 1) - p ^ n * (p - 1) ^ 2
example : E_dwork_nonnegative := dwork_remainder_nonneg

def E_dwork_slope : Prop := ∀ (p : ℝ), 2 ≤ p → ∀ n : ℕ,
  p ^ (n + 2) * (p - 1) / p ^ 2 ≤
    (p ^ (n + 2) - 1) / (p - 1) - ((n + 2 : ℕ) : ℝ)
example : E_dwork_slope := dwork_all_exponent_slope

def E_frobenius : Prop := ∀ (p : ℕ) (s x y z : R),
  s * x * y - (s * x * y) ^ p + s ^ p * (x ^ p - z) * y ^ p =
    s * x * y - s ^ p * z * y ^ p
example : E_frobenius (R := R) := frobenius_phase_split

def E_translation : Prop := ∀ (a b : ℕ) (s x y u v : R),
  -(u - s ^ a * x) * (v - s ^ b * y) + s ^ (a + b) * x * y =
    -u * v + s ^ a * x * v + s ^ b * y * u
example : E_translation (R := R) := paired_row_translation

#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bitPolynomial_zero_factor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bitPolynomial_complement
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bitPolynomial_one_factor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bitPolynomial_idempotent_expansion
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bitPolynomial_idempotent_flatness
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Pressure.dwork_remainder_sum
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Pressure.dwork_remainder_nonneg
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Pressure.dwork_all_exponent_slope
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Pressure.frobenius_phase_split
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Pressure.paired_row_translation

end Round8ContinuationBitDworkExpected

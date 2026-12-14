import Zeta23.Step4Compression.Native.TensorComparison.Digits.FiniteIdentities

/- Independently transcribed from FiniteIdentities.contracts.md, including the
   actual binomial sum and the full commutative-ring domain. -/
noncomputable section
open scoped BigOperators
open Zeta23.Step4Compression.Native.TensorComparison.Digits
universe u
namespace Round8FiniteExpected
variable {R : Type u} [CommRing R]

example (k : ℕ) (x : R) : bitPolynomial k x =
    ∑ u ∈ Finset.range (2 * k), if k ≤ u then
      (Nat.choose (2 * k - 1) u : R) * x ^ u * (1 - x) ^ (2 * k - 1 - u)
    else 0 := rfl

def E_bit2_zero : Prop := ∀ (x : R), bitPolynomial 2 x = x ^ 2 * (3 - 2 * x)
example : E_bit2_zero (R := R) := bit2_zero_multiplicity
def E_bit2_one : Prop := ∀ (x : R), bitPolynomial 2 x - 1 = -(1 - x) ^ 2 * (1 + 2 * x)
example : E_bit2_one (R := R) := bit2_one_flatness
def E_bit2_taylor : Prop := ∀ (M Y : R), M ^ 2 = M →
  bitPolynomial 2 (M + Y) = M + 3 * (1 - 2 * M) * Y ^ 2 - 2 * Y ^ 3
example : E_bit2_taylor (R := R) := bit2_idempotent_taylor

def E_bit3_zero : Prop := ∀ (x : R), bitPolynomial 3 x = x ^ 3 * (10 - 15 * x + 6 * x ^ 2)
example : E_bit3_zero (R := R) := bit3_zero_multiplicity
def E_bit3_one : Prop := ∀ (x : R), bitPolynomial 3 x - 1 = -(1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2)
example : E_bit3_one (R := R) := bit3_one_flatness
def E_bit3_taylor : Prop := ∀ (M Y : R), M ^ 2 = M →
  bitPolynomial 3 (M + Y) = M + 10 * Y ^ 3 - 15 * (1 - 2 * M) * Y ^ 4 + 6 * Y ^ 5
example : E_bit3_taylor (R := R) := bit3_idempotent_taylor
def E_dwork : Prop := ∀ (p : R), (p ^ 2 - 1) - 2 * (p - 1) = (p - 1) ^ 2
example : E_dwork (R := R) := dwork_first_tight_slope

#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bit2_zero_multiplicity
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bit2_one_flatness
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bit2_idempotent_taylor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bit3_zero_multiplicity
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bit3_one_flatness
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.bit3_idempotent_taylor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.dwork_first_tight_slope
end Round8FiniteExpected

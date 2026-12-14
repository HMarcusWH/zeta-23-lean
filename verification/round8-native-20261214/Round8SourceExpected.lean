import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Source

/- Independent exact-source checks from EXPECTED_A01_A04_BEFORE_IMPLEMENTATION.md.
   This fixture fixes the constructors as well as the theorem propositions. -/
noncomputable section
open scoped BigOperators
open Zeta23.Step4Compression.Native.ExactPrefixEnergy
universe u
namespace Round8SourceExpected

example (J : ℕ) : sourceSupport J = Finset.Ioc 0 (2 * J) := rfl
example (J : ℕ) : firstBlock J = Finset.Ioc J (J + J / 2) := rfl
example (J : ℕ) : secondBlock J = Finset.Ioc (J + J / 2) (2 * J) := rfl

variable {K : Type u} [Field K]
example (J d : ℕ) (o e : K) : rawWeight J o e d =
  if d = 0 then 0 else if d ≤ J then (ArithmeticFunction.moebius d : K)
  else if d ≤ 2 * J then (if Odd d then o else e) * (ArithmeticFunction.moebius d : K)
  else 0 := rfl
example (J : ℕ) (o e : K) : rawTotal J o e =
  ∑ d ∈ sourceSupport J, rawWeight J o e d := rfl
example (J : ℕ) (o e : K) : rawMoment J o e =
  ∑ d ∈ sourceSupport J, rawWeight J o e d / (d : K) := rfl
example (J : ℕ) : harmonicFirst K J = ∑ d ∈ firstBlock J, 1 / (d : K) := rfl
example (J : ℕ) : harmonicSecond K J = ∑ d ∈ secondBlock J, 1 / (d : K) := rfl
example (J : ℕ) : repairGap K J = harmonicFirst K J - harmonicSecond K J := rfl
example (J : ℕ) (o e : K) : repairTotal J o e = -2 * (rawTotal J o e + 2) / (J : K) := rfl
example (J : ℕ) (o e : K) : repairFirst J o e =
  (-rawMoment J o e - harmonicSecond K J * repairTotal J o e) / repairGap K J := rfl
example (J : ℕ) (o e : K) : repairSecond J o e =
  (harmonicFirst K J * repairTotal J o e + rawMoment J o e) / repairGap K J := rfl
example (J d : ℕ) (o e : K) : repairedWeight J o e d = rawWeight J o e d +
  if d ∈ firstBlock J then repairFirst J o e
  else if d ∈ secondBlock J then repairSecond J o e else 0 := rfl

def E_zero : Prop := ∀ (J : ℕ) (o e : K), rawWeight J o e 0 = 0
example : E_zero (K := K) := rawWeight_zero
def E_prefix : Prop := ∀ (J d : ℕ) (o e : K), 0 < d → d ≤ J →
  rawWeight J o e d = (ArithmeticFunction.moebius d : K)
example : E_prefix (K := K) := rawWeight_prefix
def E_odd : Prop := ∀ (J d : ℕ) (o e : K), J < d → d ≤ 2 * J → Odd d →
  rawWeight J o e d = o * (ArithmeticFunction.moebius d : K)
example : E_odd (K := K) := rawWeight_odd_tail
def E_even : Prop := ∀ (J d : ℕ) (o e : K), J < d → d ≤ 2 * J → Even d →
  rawWeight J o e d = e * (ArithmeticFunction.moebius d : K)
example : E_even (K := K) := rawWeight_even_tail
def E_outside : Prop := ∀ (J d : ℕ) (o e : K), 2 * J < d → rawWeight J o e d = 0
example : E_outside (K := K) := rawWeight_outside
def E_repaired_prefix : Prop := ∀ (J d : ℕ) (o e : K), 0 < d → d ≤ J →
  repairedWeight J o e d = (ArithmeticFunction.moebius d : K)
example : E_repaired_prefix (K := K) := repairedWeight_prefix
def E_repaired_outside : Prop := ∀ (J d : ℕ) (o e : K), 2 * J < d → repairedWeight J o e d = 0
example : E_repaired_outside (K := K) := repairedWeight_outside

def E_raw_transport : Prop := ∀ (J d : ℕ) (o e : ℚ),
  ((rawWeight J o e d : ℚ) : ℝ) = rawWeight J (o : ℝ) (e : ℝ) d
example : E_raw_transport := rawWeight_ratCast
def E_repaired_transport : Prop := ∀ (J d : ℕ) (o e : ℚ),
  ((repairedWeight J o e d : ℚ) : ℝ) = repairedWeight J (o : ℝ) (e : ℝ) d
example : E_repaired_transport := repairedWeight_ratCast

-- Freeze all three basis parameters and the separate (7/16,25/32) rule.
example (J d : ℕ) : ((repairedWeight J (0 : ℚ) 0 d : ℚ) : ℝ) =
  repairedWeight J (0 : ℝ) 0 d := by simpa only [Rat.cast_zero] using repairedWeight_ratCast J d 0 0
example (J d : ℕ) : ((repairedWeight J (1 : ℚ) 0 d : ℚ) : ℝ) =
  repairedWeight J (1 : ℝ) 0 d := by simpa only [Rat.cast_one, Rat.cast_zero] using repairedWeight_ratCast J d 1 0
example (J d : ℕ) : ((repairedWeight J (0 : ℚ) 1 d : ℚ) : ℝ) =
  repairedWeight J (0 : ℝ) 1 d := by simpa only [Rat.cast_one, Rat.cast_zero] using repairedWeight_ratCast J d 0 1
example (J d : ℕ) : ((repairedWeight J (7 / 16 : ℚ) (25 / 32) d : ℚ) : ℝ) =
  repairedWeight J (7 / 16 : ℝ) (25 / 32) d := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using repairedWeight_ratCast J d (7 / 16) (25 / 32)

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_prefix
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_odd_tail
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_even_tail
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_outside
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repairedWeight_prefix
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repairedWeight_outside
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_ratCast
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repairedWeight_ratCast
end Round8SourceExpected

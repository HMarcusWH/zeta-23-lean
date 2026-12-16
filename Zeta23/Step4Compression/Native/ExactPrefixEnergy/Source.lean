import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs

/-!
# The actual repaired parity source

The definitions below are the Round 8 source, including its unchanged Möbius
prefix and its two consecutive constant repair blocks.  The same field-valued
definition specializes to exact rational fixtures and to the real source.
No zero-exclusion or asymptotic estimate is imported.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

/-- Positive indices in the complete finite source. -/
def sourceSupport (J : ℕ) : Finset ℕ := Ioc 0 (2 * J)

/-- The first half of the repair tail.  Its endpoint is `⌊3J/2⌋`. -/
def firstBlock (J : ℕ) : Finset ℕ := Ioc J (J + J / 2)

/-- The second half of the repair tail. -/
def secondBlock (J : ℕ) : Finset ℕ := Ioc (J + J / 2) (2 * J)

variable {K : Type*} [Field K]

theorem sum_div_const {ι : Type*} (s : Finset ι) (f : ι → K) (c : K) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, sum_mul]

/-- The actual Möbius prefix and fixed odd/even tail, before repair. -/
def rawWeight (J : ℕ) (o e : K) (d : ℕ) : K :=
  if d = 0 then 0 else
  if d ≤ J then (ArithmeticFunction.moebius d : K) else
  if d ≤ 2 * J then
    (if Odd d then o else e) * (ArithmeticFunction.moebius d : K)
  else 0

/-- Unweighted moment of the actual raw source. -/
def rawTotal (J : ℕ) (o e : K) : K :=
  ∑ d ∈ sourceSupport J, rawWeight J o e d

/-- Reciprocal-weight moment of the actual raw source. -/
def rawMoment (J : ℕ) (o e : K) : K :=
  ∑ d ∈ sourceSupport J, rawWeight J o e d / (d : K)

/-- Reciprocal sum on the first actual repair block. -/
def harmonicFirst (K : Type*) [Field K] (J : ℕ) : K :=
  ∑ d ∈ firstBlock J, 1 / (d : K)

/-- Reciprocal sum on the second actual repair block. -/
def harmonicSecond (K : Type*) [Field K] (J : ℕ) : K :=
  ∑ d ∈ secondBlock J, 1 / (d : K)

/-- Determinant factor for the two equal-cardinality repair blocks. -/
def repairGap (K : Type*) [Field K] (J : ℕ) : K :=
  harmonicFirst K J - harmonicSecond K J

/-- The prescribed sum of the two repair constants. -/
def repairTotal (J : ℕ) (o e : K) : K :=
  -2 * (rawTotal J o e + 2) / (J : K)

/-- The uniquely intended constant on the first repair block. -/
def repairFirst (J : ℕ) (o e : K) : K :=
  (-rawMoment J o e - harmonicSecond K J * repairTotal J o e) / repairGap K J

/-- The uniquely intended constant on the second repair block. -/
def repairSecond (J : ℕ) (o e : K) : K :=
  (harmonicFirst K J * repairTotal J o e + rawMoment J o e) / repairGap K J

/-- Add the prescribed constants on the two actual source blocks. -/
def repairedWeight (J : ℕ) (o e : K) (d : ℕ) : K :=
  rawWeight J o e d +
    if d ∈ firstBlock J then repairFirst J o e else
    if d ∈ secondBlock J then repairSecond J o e else 0

@[simp] theorem rawWeight_zero (J : ℕ) (o e : K) : rawWeight J o e 0 = 0 := by
  simp [rawWeight]

theorem rawWeight_prefix (J d : ℕ) (o e : K) (hd : 0 < d) (hdJ : d ≤ J) :
    rawWeight J o e d = (ArithmeticFunction.moebius d : K) := by
  simp [rawWeight, hd.ne', hdJ]

theorem rawWeight_odd_tail (J d : ℕ) (o e : K) (hJd : J < d)
    (hdJ : d ≤ 2 * J) (hodd : Odd d) :
    rawWeight J o e d = o * (ArithmeticFunction.moebius d : K) := by
  have hd0 : d ≠ 0 := by omega
  simp [rawWeight, hd0, not_le.mpr hJd, hdJ, hodd]

theorem rawWeight_even_tail (J d : ℕ) (o e : K) (hJd : J < d)
    (hdJ : d ≤ 2 * J) (heven : Even d) :
    rawWeight J o e d = e * (ArithmeticFunction.moebius d : K) := by
  have hnodd : ¬ Odd d := by simpa only [Nat.not_odd_iff_even] using heven
  have hd0 : d ≠ 0 := by omega
  simp [rawWeight, hd0, not_le.mpr hJd, hdJ, hnodd]

theorem rawWeight_outside (J d : ℕ) (o e : K) (hd : 2 * J < d) :
    rawWeight J o e d = 0 := by
  have hJd : J < d := by omega
  have hd0 : d ≠ 0 := by omega
  simp [rawWeight, hd0, not_le.mpr hJd, not_le.mpr hd]

@[simp] theorem rawWeight_cutoff_zero (o e : K) (d : ℕ) : rawWeight 0 o e d = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  · exact rawWeight_outside 0 d o e (by omega)

theorem firstBlock_subset_support (J : ℕ) : firstBlock J ⊆ sourceSupport J := by
  intro d hd
  simp only [firstBlock, sourceSupport, mem_Ioc] at *
  have hhalf := Nat.div_le_self J 2
  omega

theorem secondBlock_subset_support (J : ℕ) : secondBlock J ⊆ sourceSupport J := by
  intro d hd
  simp only [secondBlock, sourceSupport, mem_Ioc] at *
  omega

theorem first_second_disjoint (J : ℕ) : Disjoint (firstBlock J) (secondBlock J) := by
  apply disjoint_left.mpr
  intro d hd₁ hd₂
  simp only [firstBlock, secondBlock, mem_Ioc] at hd₁ hd₂
  omega

@[simp] theorem repairedWeight_zero (J : ℕ) (o e : K) : repairedWeight J o e 0 = 0 := by
  simp [repairedWeight, firstBlock, secondBlock]

theorem repairedWeight_prefix (J d : ℕ) (o e : K) (hd : 0 < d) (hdJ : d ≤ J) :
    repairedWeight J o e d = (ArithmeticFunction.moebius d : K) := by
  have hf : d ∉ firstBlock J := by simp [firstBlock]; omega
  have hs : d ∉ secondBlock J := by simp [secondBlock]; omega
  simp [repairedWeight, rawWeight_prefix J d o e hd hdJ, hf, hs]

theorem repairedWeight_first (J d : ℕ) (o e : K) (hd : d ∈ firstBlock J) :
    repairedWeight J o e d = rawWeight J o e d + repairFirst J o e := by
  simp [repairedWeight, hd]

theorem repairedWeight_second (J d : ℕ) (o e : K) (hd : d ∈ secondBlock J) :
    repairedWeight J o e d = rawWeight J o e d + repairSecond J o e := by
  have hf : d ∉ firstBlock J := fun h => (disjoint_left.mp (first_second_disjoint J)) h hd
  simp [repairedWeight, hd, hf]

theorem repairedWeight_outside (J d : ℕ) (o e : K) (hd : 2 * J < d) :
    repairedWeight J o e d = 0 := by
  have hf : d ∉ firstBlock J := by
    intro h
    have := firstBlock_subset_support J h
    simp only [sourceSupport, mem_Ioc] at this
    omega
  have hs : d ∉ secondBlock J := by
    simp only [secondBlock, mem_Ioc, not_and]
    intro _
    omega
  simp [repairedWeight, rawWeight_outside J d o e hd, hf, hs]

@[simp] theorem rawWeight_ratCast (J d : ℕ) (o e : ℚ) :
    ((rawWeight J o e d : ℚ) : ℝ) = rawWeight J (o : ℝ) (e : ℝ) d := by
  unfold rawWeight
  split_ifs <;> simp

@[simp] theorem rawTotal_ratCast (J : ℕ) (o e : ℚ) :
    ((rawTotal J o e : ℚ) : ℝ) = rawTotal J (o : ℝ) (e : ℝ) := by
  simp [rawTotal]

@[simp] theorem rawMoment_ratCast (J : ℕ) (o e : ℚ) :
    ((rawMoment J o e : ℚ) : ℝ) = rawMoment J (o : ℝ) (e : ℝ) := by
  simp [rawMoment]

@[simp] theorem harmonicFirst_ratCast (J : ℕ) :
    (harmonicFirst ℚ J : ℝ) = harmonicFirst ℝ J := by
  simp [harmonicFirst]

@[simp] theorem harmonicSecond_ratCast (J : ℕ) :
    (harmonicSecond ℚ J : ℝ) = harmonicSecond ℝ J := by
  simp [harmonicSecond]

@[simp] theorem repairGap_ratCast (J : ℕ) :
    (repairGap ℚ J : ℝ) = repairGap ℝ J := by
  simp [repairGap]

@[simp] theorem repairTotal_ratCast (J : ℕ) (o e : ℚ) :
    ((repairTotal J o e : ℚ) : ℝ) = repairTotal J (o : ℝ) (e : ℝ) := by
  simp [repairTotal]

@[simp] theorem repairFirst_ratCast (J : ℕ) (o e : ℚ) :
    ((repairFirst J o e : ℚ) : ℝ) = repairFirst J (o : ℝ) (e : ℝ) := by
  simp [repairFirst]

@[simp] theorem repairSecond_ratCast (J : ℕ) (o e : ℚ) :
    ((repairSecond J o e : ℚ) : ℝ) = repairSecond J (o : ℝ) (e : ℝ) := by
  simp [repairSecond]

@[simp] theorem repairedWeight_ratCast (J d : ℕ) (o e : ℚ) :
    ((repairedWeight J o e d : ℚ) : ℝ) = repairedWeight J (o : ℝ) (e : ℝ) d := by
  unfold repairedWeight
  split_ifs <;> simp

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

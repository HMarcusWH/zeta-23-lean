import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Source
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two actual repair blocks

These are universal finite-source theorems. In particular the determinant bound
is proved from the actual reciprocal sums; it is not supplied as a hypothesis.
The uniform Möbius-specific coefficient cap is a separate obligation.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem half_add_half (J : ℕ) (heven : Even J) : J / 2 + J / 2 = J := by
  rcases heven with ⟨k, hk⟩
  omega

@[simp] theorem firstBlock_card (J : ℕ) : (firstBlock J).card = J / 2 := by
  simp [firstBlock]

theorem secondBlock_card (J : ℕ) (heven : Even J) :
    (secondBlock J).card = J / 2 := by
  have h := half_add_half J heven
  simp only [secondBlock, Nat.card_Ioc]
  omega

theorem harmonicSecond_eq_shifted (J : ℕ) (heven : Even J) :
    harmonicSecond ℝ J = ∑ d ∈ firstBlock J, 1 / ((d : ℝ) + (J / 2 : ℕ)) := by
  have hhalf := half_add_half J heven
  unfold harmonicSecond
  symm
  refine sum_bij (fun d _ => d + J / 2) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [firstBlock, secondBlock, mem_Ioc] at *
    omega
  · intro d hd e he h
    omega
  · intro e he
    have he' := mem_Ioc.mp he
    refine ⟨e - J / 2, ?_, ?_⟩
    · simp only [firstBlock, mem_Ioc]
      change J + J / 2 < e ∧ e ≤ 2 * J at he'
      omega
    · change J + J / 2 < e ∧ e ≤ 2 * J at he'
      omega
  · intro d hd
    simp only [Nat.cast_add]

private theorem paired_reciprocal_lower (j d h : ℝ) (hj : 0 < j)
    (hhalf : 2 * h = j) (hdlo : j < d) (hdhi : d ≤ j + h) :
    1 / (6 * j) ≤ 1 / d - 1 / (d + h) := by
  have hd : 0 < d := hj.trans hdlo
  have hh : 0 < h := by linarith
  have he : 0 < d + h := add_pos hd hh
  have hdhi' : d ≤ 3 * j / 2 := by linarith
  have hehi : d + h ≤ 2 * j := by linarith
  have hprod : d * (d + h) ≤ 3 * j ^ 2 := by
    calc
      _ ≤ (3 * j / 2) * (2 * j) :=
        mul_le_mul hdhi' hehi he.le (by positivity)
      _ = _ := by ring
  have hid : 1 / d - 1 / (d + h) = h / (d * (d + h)) := by
    field_simp [hd.ne', he.ne']
    ring
  rw [hid]
  apply (le_div_iff₀ (mul_pos hd he)).mpr
  calc
    _ = (d * (d + h)) / (6 * j) := by ring
    _ ≤ h := by
      apply (div_le_iff₀ (by positivity : 0 < 6 * j)).mpr
      have hr : h * (6 * j) = 3 * j ^ 2 := by rw [← hhalf]; ring
      rw [hr]
      exact hprod

/-- The actual two-block determinant is uniformly separated from zero. -/
theorem one_twelfth_le_repairGap (J : ℕ) (hJ : 0 < J) (heven : Even J) :
    (1 / 12 : ℝ) ≤ repairGap ℝ J := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hhalf : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by
      have h := half_add_half J heven
      omega)
  have hconst : (∑ _d ∈ firstBlock J, (1 / (6 * (J : ℝ)) : ℝ)) = 1 / 12 := by
    rw [sum_const, nsmul_eq_mul, firstBlock_card]
    field_simp [hj.ne']
    linarith
  rw [repairGap, harmonicFirst, harmonicSecond_eq_shifted J heven,
    ← sum_sub_distrib]
  rw [← hconst]
  apply sum_le_sum
  intro d hd
  have hd' := mem_Ioc.mp hd
  change J < d ∧ d ≤ J + J / 2 at hd'
  apply paired_reciprocal_lower (J : ℝ) (d : ℝ) (J / 2 : ℕ) hj hhalf
  · exact_mod_cast hd'.1
  · exact_mod_cast hd'.2

theorem repairGap_pos (J : ℕ) (hJ : 0 < J) (heven : Even J) :
    0 < repairGap ℝ J :=
  (by norm_num : (0 : ℝ) < 1 / 12).trans_le (one_twelfth_le_repairGap J hJ heven)

theorem repairGap_ne_zero (J : ℕ) (hJ : 0 < J) (heven : Even J) :
    repairGap ℝ J ≠ 0 := (repairGap_pos J hJ heven).ne'

theorem harmonicFirst_nonneg (J : ℕ) : 0 ≤ harmonicFirst ℝ J := by
  exact sum_nonneg fun d _ => by positivity

theorem harmonicSecond_nonneg (J : ℕ) : 0 ≤ harmonicSecond ℝ J := by
  exact sum_nonneg fun d _ => by positivity

theorem harmonicSecond_le_three_mul_gap (J : ℕ) (heven : Even J) :
    harmonicSecond ℝ J ≤ 3 * repairGap ℝ J := by
  have hhalf : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by
      have h := half_add_half J heven
      omega)
  have h : 4 * harmonicSecond ℝ J ≤ 3 * harmonicFirst ℝ J := by
    rw [harmonicSecond_eq_shifted J heven, harmonicFirst, mul_sum, mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' : J < d ∧ d ≤ J + J / 2 := mem_Ioc.mp hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast ((Nat.zero_le J).trans_lt hd'.1)
    have hdhi : (d : ℝ) ≤ (J : ℝ) + (J / 2 : ℕ) := by exact_mod_cast hd'.2
    have hh : (0 : ℝ) ≤ (J / 2 : ℕ) := Nat.cast_nonneg _
    rw [mul_one_div, mul_one_div]
    apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hdpos hh) hdpos).mpr
    linarith
  unfold repairGap
  linarith

theorem harmonicFirst_le_four_mul_gap (J : ℕ) (heven : Even J) :
    harmonicFirst ℝ J ≤ 4 * repairGap ℝ J := by
  have h := harmonicSecond_le_three_mul_gap J heven
  unfold repairGap at *
  linarith

variable {K : Type*} [Field K]

/-- Auxiliary exact algebra. The real source discharges its determinant premise below. -/
theorem repair_constants_add (J : ℕ) (o e : K) (hD : repairGap K J ≠ 0) :
    repairFirst J o e + repairSecond J o e = repairTotal J o e := by
  unfold repairFirst repairSecond
  rw [← add_div]
  apply (div_eq_iff hD).mpr
  unfold repairGap
  ring

/-- Auxiliary exact algebra for the reciprocal-weight moment. -/
theorem repair_constants_moment (J : ℕ) (o e : K) (hD : repairGap K J ≠ 0) :
    harmonicFirst K J * repairFirst J o e +
      harmonicSecond K J * repairSecond J o e = -rawMoment J o e := by
  unfold repairFirst repairSecond
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply (div_eq_iff hD).mpr
  unfold repairGap
  ring

private theorem sum_on_subset (s t : Finset ℕ) (hst : t ⊆ s) (f : ℕ → K) :
    (∑ d ∈ s, if d ∈ t then f d else 0) = ∑ d ∈ t, f d := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hst h, h⟩⟩

theorem repairedWeight_eq_two_indicators (J d : ℕ) (o e : K) :
    repairedWeight J o e d = rawWeight J o e d +
      (if d ∈ firstBlock J then repairFirst J o e else 0) +
      (if d ∈ secondBlock J then repairSecond J o e else 0) := by
  by_cases hf : d ∈ firstBlock J
  · have hs : d ∉ secondBlock J := fun h =>
      (disjoint_left.mp (first_second_disjoint J)) hf h
    simp [repairedWeight, hf, hs]
  · simp [repairedWeight, hf]

theorem sum_repairedWeight (J : ℕ) (o e : K) :
    (∑ d ∈ sourceSupport J, repairedWeight J o e d) = rawTotal J o e +
      (firstBlock J).card * repairFirst J o e +
      (secondBlock J).card * repairSecond J o e := by
  simp_rw [repairedWeight_eq_two_indicators]
  rw [sum_add_distrib, sum_add_distrib,
    sum_on_subset _ _ (firstBlock_subset_support J),
    sum_on_subset _ _ (secondBlock_subset_support J)]
  simp [rawTotal, nsmul_eq_mul]

theorem moment_repairedWeight (J : ℕ) (o e : K) :
    (∑ d ∈ sourceSupport J, repairedWeight J o e d / (d : K)) = rawMoment J o e +
      harmonicFirst K J * repairFirst J o e +
      harmonicSecond K J * repairSecond J o e := by
  have hfirst : (∑ d ∈ firstBlock J, repairFirst J o e / (d : K)) =
      harmonicFirst K J * repairFirst J o e := by
    rw [harmonicFirst, sum_mul]
    apply sum_congr rfl
    intro d hd
    ring
  have hsecond : (∑ d ∈ secondBlock J, repairSecond J o e / (d : K)) =
      harmonicSecond K J * repairSecond J o e := by
    rw [harmonicSecond, sum_mul]
    apply sum_congr rfl
    intro d hd
    ring
  simp_rw [repairedWeight_eq_two_indicators, add_div, ite_div, zero_div]
  rw [sum_add_distrib, sum_add_distrib,
    sum_on_subset _ _ (firstBlock_subset_support J),
    sum_on_subset _ _ (secondBlock_subset_support J)]
  rw [hfirst, hsecond]
  rfl

/-- Both exact repair equations hold for the actual source at every positive even cutoff. -/
theorem repaired_sum_eq_neg_two (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    (∑ d ∈ sourceSupport J, repairedWeight J o e d) = -2 := by
  have hD := repairGap_ne_zero J hJ heven
  have hj : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hhalf : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by
      have h := half_add_half J heven
      omega)
  rw [sum_repairedWeight, firstBlock_card, secondBlock_card J heven]
  calc
    _ = rawTotal J o e + (J / 2 : ℕ) *
        (repairFirst J o e + repairSecond J o e) := by ring
    _ = rawTotal J o e + (J / 2 : ℕ) * repairTotal J o e := by
      rw [repair_constants_add J o e hD]
    _ = -2 := by
      have hhalfDiv : ((J / 2 : ℕ) : ℝ) = (J : ℝ) / 2 := by linarith
      rw [hhalfDiv]
      unfold repairTotal
      field_simp [hj]
      ring

theorem repaired_moment_eq_zero (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    (∑ d ∈ sourceSupport J, repairedWeight J o e d / (d : ℝ)) = 0 := by
  rw [moment_repairedWeight, add_assoc,
    repair_constants_moment J o e (repairGap_ne_zero J hJ heven)]
  ring

/-- The explicit repair is the only pair satisfying the two exact moment equations. -/
theorem repair_constants_unique (J : ℕ) (o e a b : ℝ) (hJ : 0 < J)
    (heven : Even J)
    (hmass : rawTotal J o e + (J / 2 : ℕ) * a + (J / 2 : ℕ) * b = -2)
    (hmoment : rawMoment J o e + harmonicFirst ℝ J * a + harmonicSecond ℝ J * b = 0) :
    a = repairFirst J o e ∧ b = repairSecond J o e := by
  have hD := repairGap_ne_zero J hJ heven
  have hj : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hhalf : (2 : ℝ) * (J / 2 : ℕ) = (J : ℝ) := by
    exact_mod_cast (show 2 * (J / 2) = J by
      have h := half_add_half J heven
      omega)
  have hsum : a + b = repairTotal J o e := by
    unfold repairTotal
    apply (eq_div_iff hj).mpr
    rw [← hhalf]
    nlinarith [hmass]
  constructor
  · unfold repairFirst
    apply (eq_div_iff hD).mpr
    unfold repairGap
    rw [← hsum]
    nlinarith [hmoment]
  · unfold repairSecond
    apply (eq_div_iff hD).mpr
    unfold repairGap
    rw [← hsum]
    nlinarith [hmoment]

end Zeta23.Step4Compression.Native.ExactPrefixEnergy

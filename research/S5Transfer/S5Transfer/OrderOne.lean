import Zeta23.Step4Compression.Native.S5.LongRateComplete

/-!
The transfer uses only the native S5 development. In particular it has no
dependency on either arithmetic proof. It can be checked separately.
-/
namespace Zeta23.S5Transfer

open Filter Real Set
open scoped Topology
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Native.S5Prefix

/-- A direct upper estimate at order one. Both constants are independent
of the horizon. We use the upper half of the local theorem and the full
signed comparison with the same cutoff and quotient as in Targets. -/
theorem long_upper_of_zero_displacement
    (hz : Zeta23.OPICATerminal.displacement = 0) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ X : ℝ, admissibleX X →
      longStandard 1 X ≤ (K + C * (1 + log X)) * (log X - log (firstScale X)) := by
  obtain ⟨K, hK, localBound⟩ := local_quotient_upper
  have ha := standard_alpha_bounds 1 le_rfl
  obtain ⟨C, hC, error⟩ :=
    typeI_quotient_error 1 (standardAlpha 1) le_rfl ha.1 ha.2
  refine ⟨K, C, hK, hC, fun X hX => ?_⟩
  have h := (localBound X hX).1
  change localQuotient 1 X ≤ K * (log X - log (firstScale X)) *
      exp (Zeta23.OPICATerminal.displacement * log X) at h
  rw [hz, zero_mul, Real.exp_zero, mul_one] at h
  have e := (error X hX).2
  unfold typeIErrorPrice at e
  rw [standard_typeI_exponent_zero 1 le_rfl, Real.rpow_zero, mul_one] at e
  unfold longStandard
  linarith only [h, (abs_le.mp e).1]

/-- Every sufficiently large horizon works for both targets, with the
same ε. This direction uses the fixed-order limit, never its converse. -/
theorem eventual_bounds (hz : Zeta23.OPICATerminal.displacement = 0)
    (j : ℕ) (hj : 1 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, admissibleX X ∧ longStandard j X ≤ X ^ ε ∧
      log (1 + longStandard j X) / log X ≤ ε := by
  have hRate := long_mobius_quotient_exact_rate j hj
  rw [hz] at hRate
  filter_upwards [eventually_admissible_X, hRate.eventually (Iio_mem_nhds hε)]
    with X hX hx
  change log (1 + longStandard j X) / log X < ε at hx
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX.1
  have hT : 4 ≤ log X := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
  have hT0 : 0 < log X := by linarith
  have hn : 0 ≤ longStandard j X := (quotient_l1_nonneg_and_approx j X _).1
  have he := Real.exp_le_exp.mpr ((div_lt_iff₀ hT0).mp hx).le
  rw [Real.exp_log (by linarith : 0 < 1 + longStandard j X), mul_comm ε (log X),
    ← Real.rpow_def_of_pos hX0] at he
  exact ⟨hX, by linarith, hx.le⟩

theorem suppliers_of_zero_displacement (hz : Zeta23.OPICATerminal.displacement = 0)
    (j : ℕ) (hj : 1 ≤ j) : S5Abs j ∧ S5Contract j 0 := by
  constructor
  · intro ε hε B
    obtain ⟨X, hB, hX, h, _⟩ :=
      ((eventually_ge_atTop B).and (eventual_bounds hz j hj ε hε)).exists
    exact ⟨X, hB, hX, h⟩
  · intro ε hε B
    obtain ⟨X, hB, hX, _, h⟩ :=
      ((eventually_ge_atTop B).and (eventual_bounds hz j hj ε hε)).exists
    exact ⟨X, hB, hX, by simpa only [zero_mul, zero_add] using h⟩

end Zeta23.S5Transfer

#print axioms Zeta23.S5Transfer.long_upper_of_zero_displacement
#print axioms Zeta23.S5Transfer.eventual_bounds
#print axioms Zeta23.S5Transfer.suppliers_of_zero_displacement

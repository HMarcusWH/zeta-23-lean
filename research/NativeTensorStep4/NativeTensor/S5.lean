import NativeTensor.Compare
import Zeta23.Step4Compression.Native.S5.LongRateComplete

/-! The exact native rate is used at positive tolerance inside a
hypothetical failure. Both requested inequalities hold on the same horizon. -/

namespace Zeta23.NativeTensor
open Filter Real Set
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Zeta23.OPICATerminal Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Native.S5 Zeta23.Step4Compression.Native.S5Prefix

theorem jointHorizon (ε : ℝ) (hε : 0 < ε) (B : ℝ) :
    ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧ longStandard 1 X ≤ X ^ ε ∧
      log (1 + longStandard 1 X) / log X ≤ ε := by
  obtain ⟨K, _, _, _, cheb, Q, hq, hit⟩ :=
    prepare (ε / 2) (by linarith)
  by_contra fail
  have high : ε / 2 < displacement := by
    by_contra! hsmall
    have hnear := (long_mobius_quotient_exact_rate 1 le_rfl).eventually
      (Iio_mem_nhds (show displacement < ε by linarith))
    obtain ⟨X, hXB, hX, hx⟩ :=
      ((eventually_ge_atTop B).and (eventually_admissible_X.and hnear)).exists
    change log (1 + longStandard 1 X) / log X < ε at hx
    have hX0 : 0 < X := (Real.exp_pos _).trans_le hX.1
    have hT : 4 ≤ log X := by
      simpa only [Real.log_exp] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
    have hT0 : 0 < log X := by linarith
    have hn : 0 ≤ longStandard 1 X := (quotient_l1_nonneg_and_approx 1 X _).1
    have he := Real.exp_le_exp.mpr ((div_lt_iff₀ hT0).mp hx).le
    rw [Real.exp_log (by linarith : 0 < 1 + longStandard 1 X), mul_comm ε (log X),
        ← Real.rpow_def_of_pos hX0] at he
    exact fail ⟨X, hXB, hX, by linarith, hx.le⟩
  obtain ⟨ρ, hρ, hr⟩ := exists_right_zero_of_lt_displacement
    (θ := 1 / 2 + ε / 2) (by linarith) (by linarith)
  have hz : Zeta23.IsNontrivialZero ρ := hρ
  obtain ⟨g, P, often⟩ := hit ρ hz.1 hr hz.2.2
  exact incompatible arithmeticBound gainLowerBound cheb Q hq P g often

theorem orderOne : S5Abs 1 ∧ S5Contract 1 0 := by
  constructor
  · intro ε hε B
    obtain ⟨X, hB, hX, h, _⟩ := jointHorizon ε hε B
    exact ⟨X, hB, hX, h⟩
  · intro ε hε B
    obtain ⟨X, hB, hX, _, h⟩ := jointHorizon ε hε B
    exact ⟨X, hB, hX, by simpa only [zero_mul, zero_add] using h⟩

theorem absolute : long_mobius_abs_supplier_independent_target :=
  ⟨1, le_rfl, orderOne.1⟩

theorem contraction : long_mobius_contraction_supplier_independent_target :=
  ⟨1, le_rfl, 0, le_rfl, zero_lt_one, orderOne.2⟩

end Zeta23.NativeTensor
#print axioms Zeta23.NativeTensor.jointHorizon
#print axioms Zeta23.NativeTensor.absolute
#print axioms Zeta23.NativeTensor.contraction
#print axioms Zeta23.NativeTensor.orderOne

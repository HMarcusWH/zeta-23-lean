import Zeta23.OPICAFollowup.NativeExplicitFormula
import Zeta23.OPICATerminal.DisplacementCore
import Zeta23.CCM.NativeIntegerPrimeSource
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound

namespace Zeta23.Step4Compression.Native.S5
open Zeta23.OPICAFollowup Zeta23.OPICATerminal Zeta23.CCM
open Zeta23.OPICARound6.PrimeDeficit
noncomputable section

theorem native_displacement_eq_terminal : nativeZeroDisplacementSup = displacement := by
  have hn := native_zero_sup_bounds
  apply le_antisymm
  · unfold nativeZeroDisplacementSup
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · rw [hx]; exact displacement_nonneg
    · obtain ⟨ρ, rfl⟩ := hx
      exact max_le ((le_abs_self _).trans (displacement_bound (ρ : ℂ) ρ.property))
        displacement_nonneg
  · by_contra h
    have hlt : nativeZeroDisplacementSup < displacement := lt_of_not_ge h
    have hθ : 1 / 2 ≤ (1 / 2 : ℝ) + nativeZeroDisplacementSup := by linarith [hn.1]
    have ha : (1 / 2 : ℝ) + nativeZeroDisplacementSup - 1 / 2 < displacement := by linarith
    obtain ⟨ρ, hρ, hr⟩ := exists_right_zero_of_lt_displacement hθ ha
    have hbound := hn.2.2.1 ⟨ρ, hρ⟩
    have hrbound : ρ.re - 1 / 2 ≤ nativeZeroDisplacementSup :=
      (le_max_left _ _).trans hbound
    linarith

theorem native_prime_coefficient_eq (n : ℕ) :
    nativePrimeCoefficient n = ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := rfl

theorem native_prime_coefficient_zero : nativePrimeCoefficient 0 = 0 := by
  simp [nativePrimeCoefficient]

theorem native_prime_coefficient_one : nativePrimeCoefficient 1 = 0 := by
  simp [nativePrimeCoefficient]

theorem normalized_literal_envelope : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t : ℝ, Real.log 2 ≤ t →
      |Real.exp (-t / 2) * literalG (Real.exp t)| ≤ K * Real.exp (displacement * t) := by
  obtain ⟨K, hK, h⟩ := LiteralRampBound.literal_ramp_abs_le_displacement
  refine ⟨K, hK, ?_⟩
  intro t ht
  have hx : (2 : ℝ) ≤ Real.exp t := by
    have h' := Real.exp_le_exp.mpr ht
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h'
  have hu := h (Real.exp t) hx
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp] at hu
  calc
    |Real.exp (-t / 2) * literalG (Real.exp t)| =
        Real.exp (-t / 2) * |literalG (Real.exp t)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-t / 2) * (K * Real.exp (t * (1 / 2 + displacement))) :=
      mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
    _ = K * Real.exp (displacement * t) := by
      calc
        _ = K * (Real.exp (-t / 2) * Real.exp (t * (1 / 2 + displacement))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end Zeta23.Step4Compression.Native.S5

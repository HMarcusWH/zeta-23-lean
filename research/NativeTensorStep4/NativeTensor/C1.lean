import NativeTensor.Compare
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound
import Zeta23.RHReference.CompactEnergyClosure

/-!
Use both native parity bounds at the original quartic cutoff. Only the
chosen exponent t is needed for the literal ramp. The generated pair
receiver lives downstream, in Finish.
-/

namespace Zeta23.NativeTensor
open Filter Zeta23.CCM
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Zeta23.OPICATerminal Zeta23.OPICARound4.ArithmeticFrontier
open Zeta23.OPICARound6.PrimeDeficit Zeta23.RHReference

/-- Match the power supplied by the actual parity comparison to an upper
bound on the positive-part ramp energy on the original window. -/
theorem matchedEnergy :
    ∃ δ t C : ℝ, 0 < t ∧ 0 < δ - 3 * t ∧ BothParityPowerComparison δ ∧
      ∀ᶠ Y : ℝ in atTop, literalGEnergy Y ≤ C * Y ^ (3 * t) := by
  obtain ⟨δ, hδ, hcompare⟩ := bothParityPowerComparison_proved
  let t : ℝ := min (δ / 12) (1 / 8)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have hmargin : 0 < δ - 3 * t := by
    have : t ≤ δ / 12 := min_le_left _ _
    linarith
  obtain ⟨K, _, _, _, cheb, Q, hq, hit⟩ := prepare t ht
  obtain ⟨A, hA, env⟩ := LiteralRampBound.literal_ramp_abs_le_displacement
  refine ⟨δ, t, A ^ 2 / (2 * t), ht, hmargin, hcompare, literal_energy_eventually_le ht hA ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  by_contra bad
  have high : t < displacement := by
    by_contra! hsmall
    exact bad ((le_abs_self _).trans ((env x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ x) (by linarith)) hA)))
  obtain ⟨ρ, hρ, hr⟩ := exists_right_zero_of_lt_displacement
    (θ := 1 / 2 + t) (by linarith) (by linarith)
  have hz : Zeta23.IsNontrivialZero ρ := hρ
  obtain ⟨g, P, often⟩ := hit ρ hz.1 hr hz.2.2
  exact incompatible arithmeticBound gainLowerBound cheb Q hq P g often

/-- Retain both full slices at the same aperture, prior to forgetting
one parity at the disjunctive C1 interface. -/
theorem cofinalBoth (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : ℝ, (n : ℝ) + 2 ≤ L ∧
      EvenMomentSliceLowerBound L (originalDetectorQuarticCutoff L) (1 / (n : ℝ)) ∧
      OddMomentSliceLowerBound L (originalDetectorQuarticCutoff L) (1 / (n : ℝ)) := by
  obtain ⟨δ, t, C, _, hmargin, ⟨Y₀, h₀⟩, hupper⟩ := matchedEnergy
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨Y, h₁, h₂, hy₂, htol⟩ :=
    ((eventually_ge_atTop Y₀).and ((eventually_ge_atTop (Real.exp ((n : ℝ) + 2))).and
      (eventually_scaled_energy_small hmargin hnpos hupper))).exists
  have hlate : (n : ℝ) + 2 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h₂
  obtain ⟨he, ho⟩ := h₀ Y (max_le h₁ hy₂)
  exact ⟨Real.log Y, hlate, he.mono htol, ho.mono htol⟩

/-- Apply the original C1 receiver to the very same comparison and margin. -/
theorem nativeC1 : CofinalMomentSliceVanishingErrorBounds := by
  obtain ⟨δ, t, C, _, hmargin, hcompare, hupper⟩ := matchedEnergy
  exact c1_of_fixed_energy_upper hmargin hcompare hupper

end Zeta23.NativeTensor

#print axioms Zeta23.NativeTensor.matchedEnergy
#print axioms Zeta23.NativeTensor.cofinalBoth
#print axioms Zeta23.NativeTensor.nativeC1

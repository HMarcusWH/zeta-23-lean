import Zeta23.Step4Compression.Analytic.GWIN.FixedConductorTransfer
import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimeTail

/-! Generic centering for the fixed-conductor selector.

The signed diagonal window is an explicit input. Coefficients zero and two
give opposite one-sided samples, and the oscillation estimate transfers both
samples to the same point. No arithmetic theorem, polar supplier, or old
signed-window proof is imported here. -/

noncomputable section
open Real Set Filter MeasureTheory
namespace Zeta23.Step4Compression.Analytic.GWIN

/-- Opposite signed samples control the center if both samples are close to it. -/
theorem abs_le_of_opposite_diagonal_samples {v w z ε δ : ℝ}
    (upper : w ≤ ε) (lower : -z ≤ ε)
    (hw : |w - v| ≤ δ) (hz : |z - v| ≤ δ) :
    |v| ≤ ε + δ := by
  obtain ⟨hwlo, _⟩ := abs_le.mp hw
  obtain ⟨_, hzhi⟩ := abs_le.mp hz
  exact abs_le.mpr ⟨by linarith only [lower, hzhi],
    by linarith only [upper, hwlo]⟩

/-- A signed diagonal window identifies the center in both directions.
The retained factor two is absorbed only after obtaining the absolute bound. -/
theorem stretched_tail_of_diagonal_oscillation {R : ℝ → ℝ}
    (win : FixedPairWindow R R)
    (osc : ∀ᶠ v : ℝ in atTop, ∀ w ≥ v,
      |R (exp w) - R (exp v)| ≤ exp (-v ^ (11/20 : ℝ))) :
    StretchedExponentialTail R := by
  refine ⟨1/2, by norm_num, ?_⟩
  have grow : Tendsto (fun v : ℝ => exp ((1/2 : ℝ) * v ^ (11/20 : ℝ)))
      atTop atTop :=
    tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by norm_num))
  filter_upwards [win, osc, grow.eventually_ge_atTop 2,
    tendsto_exp_atTop.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℝ)]
    with v hW hO hg h2 hv
  obtain ⟨w, hw, hU⟩ := hW 0 ⟨le_rfl, (exp_pos v).le⟩
  obtain ⟨z, hz, hD⟩ := hW 2 ⟨by norm_num, h2⟩
  have hab := abs_le_of_opposite_diagonal_samples
    (by simpa only [zero_mul, sub_zero] using hU)
    (show -R (exp z) ≤ exp (-v) by linarith only [hD])
    (hO w hw.1) (hO z hz.1)
  have he : exp (-v) ≤ exp (-v ^ (11/20 : ℝ)) := by
    apply exp_le_exp.mpr
    have hpow : v ^ (11/20 : ℝ) ≤ v ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
    exact neg_le_neg (by simpa only [Real.rpow_one] using hpow)
  calc
    |R (exp v)| ≤ exp (-v) + exp (-v ^ (11/20 : ℝ)) := hab
    _ ≤ 2 * exp (-v ^ (11/20 : ℝ)) := by linarith only [he]
    _ ≤ exp ((1/2 : ℝ) * v ^ (11/20 : ℝ)) * exp (-v ^ (11/20 : ℝ)) :=
      mul_le_mul_of_nonneg_right hg (exp_pos _).le
    _ = exp (-(1/2 : ℝ) * v ^ (11/20 : ℝ)) := by
      rw [← exp_add]
      congr 1
      ring

/-- The exact centered partial-sum identity, count estimate, and diagonal
window imply the tail. The count estimate and window remain separate premises. -/
theorem stretched_tail_of_count_and_diagonal_window
    (a : ℕ → ℝ) (density c : ℝ) (R : ℝ → ℝ)
    (count : FixedConductorChebyshev
      (fun x => ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) density)
    (win : FixedPairWindow R R)
    (centering : ∀ x : ℝ, 1 ≤ x → R x =
      (∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) / t ^ 2)
        - density * log x - c) :
    StretchedExponentialTail R := by
  apply stretched_tail_of_diagonal_oscillation win
  apply oscillation_of_fixed_conductor_chebyshev count
  exact partial_sum_increments a density c R centering

end Zeta23.Step4Compression.Analytic.GWIN

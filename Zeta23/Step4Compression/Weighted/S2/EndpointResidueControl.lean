import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Endpoint control from an absolutely summable residue series. Strict location
is pointwise in the occurrence index: no common positive exponent gap is
assumed. This generic analytic lemma does not supply an arithmetic zero-free
line or an arithmetic cancellation premise.
-/

noncomputable section
open Filter Complex
open scoped Topology

namespace Zeta23.Step4Compression.Weighted.S2

/-- Tannery's theorem removes a summable family of powers with individually
negative exponents, even when those exponents approach zero. -/
theorem strict_residue_majorant_tendsto_zero {ι : Type*}
    (σ b : ι → ℝ) (θ : ℝ) (hb : ∀ i, 0 ≤ b i) (hsum : Summable b)
    (hσ : ∀ i, σ i < θ) :
    Tendsto (fun x : ℝ => ∑' i, b i * x ^ (σ i - θ)) atTop (𝓝 0) := by
  have hpoint (i : ι) :
      Tendsto (fun x : ℝ => b i * x ^ (σ i - θ)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_const_nhds (x := b i)).mul
        (tendsto_rpow_neg_atTop (sub_pos.mpr (hσ i)))
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ i, ‖b i * x ^ (σ i - θ)‖ ≤ b i := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx i
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hb i) (Real.rpow_nonneg (zero_le_one.trans hx) _))]
    exact mul_le_of_le_one_right (hb i)
      (Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr (hσ i).le))
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum hpoint hbound

/-- An absolutely summable strict-left residue series and a lower contour
are little-o at the boundary exponent. The amplitude ε is arbitrary. -/
theorem eventual_residue_bound_of_strict_locations {ι : Type*}
    (ρ a : ι → ℂ) {θ C ε : ℝ} (hθ : (1 : ℝ) / 16 < θ)
    (hC : 0 ≤ C) (hε : 0 < ε) (loc : ∀ i, (ρ i).re < θ)
    (hsum : Summable fun i => ‖a i‖) :
    ∀ᶠ x : ℝ in atTop,
      C * x ^ ((1 : ℝ) / 16 - 1) +
        ‖∑' i, a i * (x : ℂ) ^ (ρ i - 1)‖ ≤ ε * x ^ (θ - 1) := by
  have hmajor := strict_residue_majorant_tendsto_zero
    (fun i => (ρ i).re) (fun i => ‖a i‖) θ (fun _ => norm_nonneg _) hsum loc
  have hline : Tendsto (fun x : ℝ => C * x ^ ((1 : ℝ) / 16 - θ))
      atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_rpow_neg_atTop (sub_pos.mpr hθ))
  have hlimit : Tendsto (fun x : ℝ => C * x ^ ((1 : ℝ) / 16 - θ) +
      ∑' i, ‖a i‖ * x ^ ((ρ i).re - θ)) atTop (𝓝 0) := by
    simpa only [zero_add] using hline.add hmajor
  filter_upwards [hlimit.eventually (Iio_mem_nhds hε),
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hnorm (i : ι) : ‖a i * (x : ℂ) ^ (ρ i - 1)‖ =
      (‖a i‖ * x ^ ((ρ i).re - θ)) * x ^ (θ - 1) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.one_re, mul_assoc, ← Real.rpow_add hx0]
    congr 2
    ring
  have hdom (i : ι) : ‖a i * (x : ℂ) ^ (ρ i - 1)‖ ≤
      ‖a i‖ * x ^ (θ - 1) := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (sub_nonpos.mpr (loc i).le)))
      (Real.rpow_nonneg hx0.le _)
  have hnormsum : Summable (fun i => ‖a i * (x : ℂ) ^ (ρ i - 1)‖) := by
    apply (hsum.mul_right (x ^ (θ - 1))).of_norm_bounded
    intro i
    simpa only [norm_norm] using hdom i
  have hseries : ‖∑' i, a i * (x : ℂ) ^ (ρ i - 1)‖ ≤
      (∑' i, ‖a i‖ * x ^ ((ρ i).re - θ)) * x ^ (θ - 1) := by
    calc
      _ ≤ ∑' i, ‖a i * (x : ℂ) ^ (ρ i - 1)‖ := norm_tsum_le_tsum_norm hnormsum
      _ = _ := by simp_rw [hnorm]; rw [tsum_mul_right]
  have hlineeq : C * x ^ ((1 : ℝ) / 16 - 1) =
      (C * x ^ ((1 : ℝ) / 16 - θ)) * x ^ (θ - 1) := by
    rw [mul_assoc, ← Real.rpow_add hx0]
    congr 2
    ring
  calc
    _ ≤ C * x ^ ((1 : ℝ) / 16 - 1) +
        (∑' i, ‖a i‖ * x ^ ((ρ i).re - θ)) * x ^ (θ - 1) :=
      by simpa only [add_comm] using (add_le_add_left hseries
        (C * x ^ ((1 : ℝ) / 16 - 1)))
    _ = (C * x ^ ((1 : ℝ) / 16 - θ) +
        ∑' i, ‖a i‖ * x ^ ((ρ i).re - θ)) * x ^ (θ - 1) := by
      rw [hlineeq, add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hx0.le _)

end Zeta23.Step4Compression.Weighted.S2

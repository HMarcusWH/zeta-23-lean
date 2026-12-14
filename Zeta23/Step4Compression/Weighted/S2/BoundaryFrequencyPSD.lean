import Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

noncomputable section
open Filter Complex MeasureTheory Set Matrix
open scoped Topology Interval ComplexOrder ComplexConjugate

namespace Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro

@[simp] theorem star_wave (ω t : ℝ) : star (wave ω t) = wave (-ω) t := by
  rw [Complex.star_def, wave, wave, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem star_mean (f : ℝ → ℂ) (L : ℝ) :
    star (mean f L) = mean (fun t => star (f t)) L := by
  simp [Complex.star_def, mean, intervalIntegral.intervalIntegral_conj]

theorem mean_nonneg_limit (f : ℝ → ℂ) {c : ℂ}
    (hloc : ∀ L : ℝ, 0 ≤ L → IntervalIntegrable f volume 0 L)
    (hp : ∀ᶠ t : ℝ in atTop, 0 ≤ f t)
    (hm : Tendsto (mean f) atTop (𝓝 c)) : 0 ≤ c := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 hp
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have hinv : Tendsto (fun L : ℝ => (L : ℂ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℝ => (1 : ℝ) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [Function.comp_def, Complex.ofReal_inv] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hsmall := hinv.mul_const (∫ t in (0 : ℝ)..B, f t)
  have htend : Tendsto (fun L : ℝ => mean f L -
      (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..B, f t) atTop (𝓝 c) := by
    simpa using hm.sub hsmall
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (0 : ℝ)] with L hBL hL
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hloc B hB) ((hloc B hB).symm.trans (hloc L hL.le))
  have he : mean f L - (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..B, f t =
      (L : ℂ)⁻¹ * ∫ t in B..L, f t := by
    rw [mean, ← hsplit]
    ring
  rw [he]
  apply mul_nonneg
  · exact_mod_cast (inv_nonneg.mpr hL.le : (0 : ℝ) ≤ L⁻¹)
  · rw [intervalIntegral.integral_of_le hBL]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hA t ((le_max_left _ _).trans ht.1.le)

theorem coefficient_conjugate (F : ℝ → ℂ) (b : ℝ → ℂ)
    (hreal : ∀ t, star (F t) = F t)
    (hmean : ∀ τ : ℝ, Tendsto (fun L => mean (fun t => F t * wave (-τ) t) L)
      atTop (𝓝 (b τ))) (τ : ℝ) : b (-τ) = star (b τ) := by
  have hs := (Complex.continuous_conj.continuousAt.tendsto).comp (hmean τ)
  have hs' : Tendsto (fun L => star (mean (fun t => F t * wave (-τ) t) L))
      atTop (𝓝 (star (b τ))) := by
    simpa [Function.comp_def, Complex.star_def] using hs
  have he (L : ℝ) : star (mean (fun t => F t * wave (-τ) t) L) =
      mean (fun t => F t * wave (-(-τ)) t) L := by
    rw [star_mean]
    congr 1
    funext t
    simp [hreal]
  simp_rw [he] at hs'
  exact tendsto_nhds_unique (hmean (-τ)) hs'

theorem mean_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (L : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 L) :
    mean (fun t => ∑ i ∈ s, f i t) L = ∑ i ∈ s, mean (f i) L := by
  simp only [mean, intervalIntegral.integral_finsetSum h, Finset.mul_sum]

theorem mean_const_mul (c : ℂ) (f : ℝ → ℂ) (L : ℝ) :
    mean (fun t => c * f t) L = c * mean f L := by
  simp only [mean, intervalIntegral.integral_const_mul, mul_left_comm]

/-- Positivity of the actual one-sided error gives a finite boundary-frequency
Gram restriction. The coefficient premise is a literal Cesaro limit; it is
proved for summable frequency series in `BoundaryCesaro.coefficient_extraction`.
It is not a prime-selection or a nonvanishing hypothesis. -/
theorem frequency_posSemidef (F : ℝ → ℂ) (b : ℝ → ℂ)
    (hloc : ∀ L : ℝ, 0 ≤ L → IntervalIntegrable F volume 0 L)
    (hreal : ∀ t, star (F t) = F t)
    (hu : ∀ᶠ t : ℝ in atTop, F t ≤ 1)
    (hmean : ∀ τ : ℝ, Tendsto (fun L => mean (fun t => F t * wave (-τ) t) L)
      atTop (𝓝 (b τ)))
    (n : ℕ) (freq : Fin n → ℝ) (hfreq : Function.Injective freq) :
    Matrix.PosSemidef (fun i j : Fin n =>
      (if i = j then (1 : ℂ) else 0) - b (freq i - freq j)) := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    have hb := coefficient_conjugate F b hreal hmean (freq j - freq i)
    have he : -(freq j - freq i) = freq i - freq j := by ring
    rw [he] at hb
    by_cases hij : i = j
    · subst j
      simp only [ite_true, star_sub, star_one, ← hb]
    · simp [hij, Ne.symm hij, star_sub, ← hb]
  · intro z
    let P : ℝ → ℂ := fun t => ∑ i : Fin n, z i * wave (freq i) t
    let f : ℝ → ℂ := fun t => (1 - F t) * (star (P t) * P t)
    have hPc : Continuous P := continuous_finsetSum _
      (fun i _ => continuous_const.mul (continuous_wave (freq i)))
    have hfloc (L : ℝ) (hL : 0 ≤ L) : IntervalIntegrable f volume 0 L :=
      (intervalIntegrable_const.sub (hloc L hL)).mul_continuousOn
        (hPc.star.mul hPc).continuousOn
    have hfp : ∀ᶠ t : ℝ in atTop, 0 ≤ f t := by
      filter_upwards [hu] with t ht
      dsimp [f]
      exact mul_nonneg (sub_nonneg.mpr ht) (star_mul_self_nonneg _)
    have expand (t : ℝ) : f t =
        ∑ i : Fin n, ∑ j : Fin n,
          (star (z i) * z j) * ((1 - F t) * wave (-(freq i - freq j)) t) := by
      have hstar : star (P t) = ∑ i : Fin n, star (z i) * wave (-freq i) t := by
        dsimp [P]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul]
        change star (z i) * star (wave (freq i) t) = star (z i) * wave (-freq i) t
        rw [star_wave]
      change (1 - F t) * (star (P t) * P t) = _
      rw [hstar]
      change (1 - F t) * ((∑ i : Fin n, star (z i) * wave (-freq i) t) *
        (∑ j : Fin n, z j * wave (freq j) t)) = _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show -(freq i - freq j) = -freq i + freq j by ring, ← wave_mul]
      ring
    have hterm (i j : Fin n) :
        Tendsto (fun L : ℝ => mean (fun t => (1 - F t) *
          wave (-(freq i - freq j)) t) L) atTop
          (𝓝 ((if i = j then (1 : ℂ) else 0) - b (freq i - freq j))) := by
      have hmeanWave := mean_wave_tendsto (-(freq i - freq j))
      have hiff : (-(freq i - freq j) = 0) ↔ i = j := by
        simp only [neg_eq_zero, sub_eq_zero, hfreq.eq_iff]
      simp only [hiff] at hmeanWave
      apply (hmeanWave.sub (hmean (freq i - freq j))).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      simp only [mean, sub_mul, one_mul]
      rw [intervalIntegral.integral_sub
        ((continuous_wave _).intervalIntegrable _ _)
        ((hloc L hL).mul_continuousOn (continuous_wave _).continuousOn)]
      ring
    have hsum : Tendsto (fun L : ℝ =>
        ∑ i : Fin n, ∑ j : Fin n, (star (z i) * z j) *
          mean (fun t => (1 - F t) * wave (-(freq i - freq j)) t) L)
        atTop (𝓝 (∑ i : Fin n, ∑ j : Fin n, (star (z i) * z j) *
          ((if i = j then (1 : ℂ) else 0) - b (freq i - freq j)))) :=
      tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _
        (fun j _ => (tendsto_const_nhds (x := star (z i) * z j)).mul (hterm i j)))
    have hm : Tendsto (mean f) atTop
        (𝓝 (∑ i : Fin n, ∑ j : Fin n, (star (z i) * z j) *
          ((if i = j then (1 : ℂ) else 0) - b (freq i - freq j)))) := by
      apply hsum.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      have hint (i j : Fin n) : IntervalIntegrable (fun t =>
          (star (z i) * z j) * ((1 - F t) * wave (-(freq i - freq j)) t)) volume 0 L :=
        (((intervalIntegrable_const.sub (hloc L hL)).mul_continuousOn
          (continuous_wave _).continuousOn).const_mul _)
      have hfun : f = fun t => ∑ i : Fin n, ∑ j : Fin n,
          (star (z i) * z j) * ((1 - F t) * wave (-(freq i - freq j)) t) := funext expand
      have hintOuter (i : Fin n) : IntervalIntegrable (fun t => ∑ j : Fin n,
          (star (z i) * z j) * ((1 - F t) * wave (-(freq i - freq j)) t)) volume 0 L := by
        simpa only [Finset.sum_fn] using
          IntervalIntegrable.sum Finset.univ (fun j _ => hint i j)
      rw [hfun, mean_finsetSum Finset.univ
        (fun (i : Fin n) (t : ℝ) => ∑ j : Fin n,
          (star (z i) * z j) * ((1 - F t) * wave (-(freq i - freq j)) t))
        L (fun i _ => hintOuter i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [mean_finsetSum Finset.univ
        (fun (j : Fin n) (t : ℝ) =>
          (star (z i) * z j) * ((1 - F t) * wave (-(freq i - freq j)) t))
        L (fun j _ => hint i j)]
      simp only [mean_const_mul]
    have hn := mean_nonneg_limit f hfloc hfp hm
    simpa [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc,
      mul_left_comm, mul_comm] using hn

end Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro

import Zeta23.OPICATerminal.Analytic.LiteralRampBound.ExponentialTest
import Zeta23.OPICATerminal.DisplacementCore
import Zeta23.OPICARound6.PrimeDeficit.Source
import Zeta23.CCM.DictionaryTentMollifierLimit
import Zeta23.CCM.DictionaryDeterministicRHS
import Zeta23.WeilEF.Main
import Zeta23.ExplicitFormula.Bridge
import Zeta23.GammaFacts.Complete
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual Weil formula for continuous compact tests with fixed zero and
archimedean dominators. The smooth formula is applied to the canonical
mollifications and all four channels pass to the limit. -/

noncomputable section

namespace Zeta23.OPICATerminal.LiteralRampBound

open Complex Filter MeasureTheory Set ContinuousLinearMap
open Zeta23.CCM
open Zeta23.OPICARound6.PrimeDeficit
open scoped ArithmeticFunction Convolution FourierTransform Pointwise Topology

private def mollify (k : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  dictionaryTentMollifier n ⋆[lsmul ℝ ℝ, volume] k

private theorem mollify_eq_complexConvolution (k : ℝ → ℂ) (n : ℕ) :
    mollify k n = dictionaryTentMollifierComplex n ⋆[mul ℂ ℂ, volume] k := by
  funext x
  unfold mollify
  rw [convolution_lsmul, convolution_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => Complex.real_smul

private theorem mollify_contDiff {k : ℝ → ℂ} (hk : Continuous k) (n : ℕ) :
    ContDiff ℝ 2 (mollify k n) :=
  (dictionaryTentMollifier_hasCompactSupport n).contDiff_convolution_left
    (lsmul ℝ ℝ) (contDiff_dictionaryTentMollifier n 2) hk.locallyIntegrable

private theorem mollify_compactSupport {k : ℝ → ℂ} (hs : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (mollify k n) :=
  (dictionaryTentMollifier_hasCompactSupport n).convolution (lsmul ℝ ℝ) hs

private theorem mollify_tendsto {k : ℝ → ℂ} (hk : Continuous k) (x : ℝ) :
    Tendsto (fun n : ℕ => mollify k n x) atTop (𝓝 (k x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    dictionaryTentMollifierBump_rOut_tendsto_zero hk x

private theorem mollify_support {k : ℝ → ℂ} {L : ℝ}
    (hs : tsupport k ⊆ Icc (-L) L) (n : ℕ) :
    tsupport (mollify k n) ⊆ Icc (-(L + 1)) (L + 1) := by
  rw [mollify_eq_complexConvolution]
  refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_Icc
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
  have huAbs := dictionaryTentMollifierComplex_support_abs_le_one n hu
  have hvAbs := abs_le.mpr (hs (subset_tsupport _ hv))
  exact abs_le.mp ((abs_add_le u v).trans (by linarith))

private theorem paperFT_mollify {k : ℝ → ℂ} (hk : Continuous k)
    (hs : HasCompactSupport k) (n : ℕ) (z : ℂ) :
    paperFT (mollify k n) z = dictionaryTentMollifierTransform n z * paperFT k z := by
  rw [mollify_eq_complexConvolution]
  exact paperFT_mul_convolution_eq_of_continuous_compactSupport
    (continuous_dictionaryTentMollifierComplex n)
    (dictionaryTentMollifierComplex_hasCompactSupport n) hk hs z

private theorem paperFT_mollify_tendsto {k : ℝ → ℂ} (hk : Continuous k)
    (hs : HasCompactSupport k) (z : ℂ) :
    Tendsto (fun n : ℕ => paperFT (mollify k n) z) atTop (𝓝 (paperFT k z)) := by
  simpa only [paperFT_mollify hk hs, one_mul] using
    (dictionaryTentMollifierTransform_tendsto_one z).mul_const (paperFT k z)

private theorem continuous_paperFT_real {k : ℝ → ℂ} (hk : Integrable k) :
    Continuous (fun r : ℝ => paperFT k (r : ℂ)) := by
  have hF : Continuous (𝓕 k) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hk
  simpa only [paperFT_ofReal_eq_fourier, Function.comp_def] using
    hF.comp (show Continuous (fun r : ℝ => -r / (2 * Real.pi)) by fun_prop)

private theorem mollify_prime_tendsto {k : ℝ → ℂ} (hk : Continuous k)
    (hs : HasCompactSupport k) :
    Tendsto (fun n : ℕ => dictionaryPrimeRHS (mollify k n)) atTop
      (𝓝 (dictionaryPrimeRHS k)) := by
  obtain ⟨L, hL⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hks : tsupport k ⊆ Icc (-L) L := by
    intro u hu
    have hm := hL hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact abs_le.mp hm
  have hks' : tsupport k ⊆ Icc (-(L + 1)) (L + 1) := by
    intro u hu
    have hm := hks hu
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hmoll (n : ℕ) := dictionaryPrimeRHS_eq_finset (mollify_support hks n)
  simp only [hmoll, dictionaryPrimeRHS_eq_finset hks']
  apply Tendsto.neg
  refine tendsto_finsetSum _ ?_
  intro q _
  exact tendsto_const_nhds.mul
    ((mollify_tendsto hk (Real.log q)).add (mollify_tendsto hk (-Real.log q)))

private theorem mollify_arch_tendsto {k : ℝ → ℂ} (hk : Continuous k)
    (hs : HasCompactSupport k)
    (ha : Integrable (fun r : ℝ => ‖paperFT k (r : ℂ)‖ * |mu r|)) :
    Tendsto
      (fun n : ℕ => ∫ r : ℝ, paperFT (mollify k n) (r : ℂ) * (mu r : ℂ)) atTop
      (𝓝 (∫ r : ℝ, paperFT k (r : ℂ) * (mu r : ℂ))) := by
  refine tendsto_integral_of_dominated_convergence
    (fun r => Real.exp (1 / 2 : ℝ) * (‖paperFT k (r : ℂ)‖ * |mu r|)) ?_
      (ha.const_mul _) ?_ ?_
  · intro n
    have hkInt : Integrable (mollify k n) :=
      (mollify_contDiff hk n).continuous.integrable_of_hasCompactSupport
      (mollify_compactSupport hs n)
    exact ((continuous_paperFT_real hkInt).mul
      (Complex.continuous_ofReal.comp gammaFacts.smooth.continuous)).aestronglyMeasurable
  · intro n
    filter_upwards with r
    rw [paperFT_mollify hk hs, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (norm_dictionaryTentMollifierTransform_le_exp_half n (by simp))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  · exact Eventually.of_forall fun r =>
      (paperFT_mollify_tendsto hk hs (r : ℂ)).mul_const (mu r : ℂ)

/-- The actual zeta explicit formula extends to a continuous compactly
supported test when the absolute zero and archimedean dominators are integrable. -/
theorem EF_lit_of_continuous_compact_with_dominators
    {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k)
    (hz : Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) * ‖paperFT k (gammaOf ρ)‖))
    (ha : Integrable (fun r : ℝ => ‖paperFT k (r : ℂ)‖ * |mu r|)) :
    Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    (∑' ρ : zetaZeroConfig.carrier,
      (zetaZeroConfig.mult ρ : ℂ) * paperFT k (gammaOf ρ)) = EF.literatureRHS k := by
  have hsummable : Summable (fun ρ : zetaZeroConfig.carrier =>
      ‖(zetaZeroConfig.mult ρ : ℂ) * paperFT k (gammaOf ρ)‖) := by
    simpa only [norm_mul, Complex.norm_natCast] using hz
  refine ⟨hsummable.of_norm, ?_⟩
  have hzero : Tendsto
      (fun n : ℕ => ∑' ρ : zetaZeroConfig.carrier,
        (zetaZeroConfig.mult ρ : ℂ) * paperFT (mollify k n) (gammaOf ρ))
      atTop (𝓝 (∑' ρ : zetaZeroConfig.carrier,
        (zetaZeroConfig.mult ρ : ℂ) * paperFT k (gammaOf ρ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (hsummable.mul_left (Real.exp (1 / 2 : ℝ)))
      (fun ρ => tendsto_const_nhds.mul (paperFT_mollify_tendsto hk hs _)) ?_
    exact Eventually.of_forall fun n ρ => by
      rw [paperFT_mollify hk hs, mul_left_comm, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact norm_dictionaryTentMollifierTransform_le_exp_half n
        (WeilEF.abs_gammaOf_im_le (zetaZeroConfig.strip _ ρ.property))
  have hpole : Tendsto (fun n : ℕ => dictionaryPoleRHS (mollify k n)) atTop
      (𝓝 (dictionaryPoleRHS k)) :=
    (paperFT_mollify_tendsto hk hs (I / 2)).add (paperFT_mollify_tendsto hk hs (-I / 2))
  have harch : Tendsto (fun n : ℕ => dictionaryArchRHS (mollify k n)) atTop
      (𝓝 (dictionaryArchRHS k)) := by
    simpa only [dictionaryArchRHS, EF.gamma_term] using mollify_arch_tendsto hk hs ha
  have hrhs : Tendsto (fun n : ℕ => EF.literatureRHS (mollify k n)) atTop
      (𝓝 (EF.literatureRHS k)) := by
    simpa only [literatureRHS_eq_dictionaryChannels] using
      (hpole.add (mollify_prime_tendsto hk hs)).add harch
  have heq : (fun n : ℕ => ∑' ρ : zetaZeroConfig.carrier,
      (zetaZeroConfig.mult ρ : ℂ) * paperFT (mollify k n) (gammaOf ρ)) =
      fun n : ℕ => EF.literatureRHS (mollify k n) := by
    funext n
    exact (WeilEF.EF_lit_zetaZeroConfig _ (mollify_contDiff hk n)
      (mollify_compactSupport hs n)).2
  rw [heq] at hzero
  exact tendsto_nhds_unique hzero hrhs

/-- A summable absolute weight for the ramp transform at each actual zero. -/
def zeroRampWeight (ρ : zetaZeroConfig.carrier) : ℝ :=
  (zetaZeroConfig.mult ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖

theorem summable_zeroRampWeight : Summable zeroRampWeight := by
  have hs := (WeilEF.zero_sum_inv_sq zetaSeam).mul_left 3
  refine Summable.of_norm_bounded_eventually hs ?_
  have hfin : ((fun ρ : zetaZeroConfig.carrier => (ρ : ℂ)) ⁻¹'
      (zetaZeroConfig.window (-1) 1)).Finite :=
    (zetaZeroConfig.finite_window (-1) 1).preimage Subtype.val_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with ρ hρ
  have him : 1 ≤ |(ρ : ℂ).im| := by
    by_contra h
    rw [not_le, abs_lt] at h
    apply hρ
    exact ⟨ρ.property, h.1, h.2.le⟩
  have h1 := Complex.abs_im_le_norm (ρ : ℂ)
  have h2 : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ) - 1‖ := by
    simpa using Complex.abs_im_le_norm ((ρ : ℂ) - 1)
  have hprod : |(ρ : ℂ).im| ^ 2 ≤ ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ := by
    rw [norm_mul, pow_two]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hstrip := WeilEF.abs_gammaOf_im_le (zetaZeroConfig.strip _ ρ.property)
  have hsq : 1 + Complex.normSq (gammaOf (ρ : ℂ)) ≤
      3 * ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ := by
    rw [Complex.normSq_apply, WeilEF.gammaOf_re]
    rw [abs_le] at hstrip
    nlinarith [sq_abs (ρ : ℂ).im, mul_nonneg (sub_nonneg.mpr hstrip.2)
      (show 0 ≤ (gammaOf (ρ : ℂ)).im + 1 / 2 by linarith [hstrip.1]),
      mul_nonneg (sub_nonneg.mpr him) (show 0 ≤ |(ρ : ℂ).im| + 1 by positivity)]
  have him0 : 0 < |(ρ : ℂ).im| := zero_lt_one.trans_le him
  have hden : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ :=
    lt_of_lt_of_le (by positivity) hprod
  have hnorm : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
    linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  unfold zeroRampWeight
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
  change (zetaZeroConfig.mult ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ ≤
    3 * ((zetaZeroConfig.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf (ρ : ℂ))))
  rw [← mul_div_assoc, div_le_div_iff₀ hden hnorm]
  calc
    (zetaZeroConfig.mult ρ : ℝ) * (1 + Complex.normSq (gammaOf (ρ : ℂ))) ≤
        (zetaZeroConfig.mult ρ : ℝ) * (3 * ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖) :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = 3 * (zetaZeroConfig.mult ρ : ℝ) * ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ := by ring

/-- An integrable absolute weight for the archimedean term of the ramp. -/
theorem integrable_mu_div_quadratic :
    Integrable (fun r : ℝ => |mu r| / (r ^ 2 + 1 / 4)) := by
  obtain ⟨C, hC, hmu⟩ := EF.abs_mu_le_of_gammaFacts gammaFacts
  have hbase : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
  refine (hbase.const_mul (8 * C)).mono'
    (gammaFacts.smooth.continuous.abs.div (by fun_prop)
      (by intro r; positivity)).aestronglyMeasurable ?_
  filter_upwards with r
  have hr : 0 < 1 + |r| := by positivity
  have hd : 0 < r ^ 2 + 1 / 4 := by positivity
  have hquad : (1 + |r|) ^ (2 : ℝ) ≤ 8 * (r ^ 2 + 1 / 4) := by
    rw [Real.rpow_two]
    nlinarith [sq_abs r, sq_nonneg (1 - |r|), sq_nonneg r]
  have hpow : (1 + |r|) ^ (1 / 2 : ℝ) ≤
      8 * (r ^ 2 + 1 / 4) * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
    rw [show (1 / 2 : ℝ) = 2 + -(3 / 2) by norm_num, Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right hquad (Real.rpow_nonneg hr.le _)
  -- Keep the quadratic factor visible until it cancels against the denominator.
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hd.le),
    div_le_iff₀ hd, Real.norm_eq_abs]
  calc
    |mu r| ≤ C * (1 + |r|) ^ (1 / 2 : ℝ) := hmu r
    _ ≤ C * (8 * (r ^ 2 + 1 / 4) * (1 + |r|) ^ (-(3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow hC
    _ = 8 * C * (1 + |r|) ^ (-(3 / 2 : ℝ)) * (r ^ 2 + 1 / 4) := by ring


/-- The actual zero channel and its constant limiting term. -/
def zeroTestSum (x : ℝ) : ℂ :=
  ∑' ρ : zetaZeroConfig.carrier,
    (zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ)

def zeroTestLimit : ℂ :=
  ∑' ρ : zetaZeroConfig.carrier,
    -(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))

/-- The actual archimedean channel and its constant limiting term. -/
def archTestIntegral (x : ℝ) : ℂ :=
  ∫ r : ℝ, paperFT (exponentialRampTest x) (r : ℂ) * (mu r : ℂ)

def archTestLimit : ℂ :=
  ∫ r : ℝ, ((mu r / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ)

def zeroRampWeightSum : ℝ := ∑' ρ, zeroRampWeight ρ

def muQuadraticMass : ℝ := ∫ r : ℝ, |mu r| / (r ^ 2 + 1 / 4)

private theorem gammaOf_transform_parameter (ρ : ℂ) :
    1 / 2 + I * gammaOf ρ = ρ := by
  unfold gammaOf
  rw [Complex.div_I]
  calc
    1 / 2 + I * -((ρ - 1 / 2) * I) = 1 / 2 - (ρ - 1 / 2) * I ^ 2 := by ring
    _ = ρ := by rw [Complex.I_sq]; ring

private theorem zeroRe_bounds (ρ : zetaZeroConfig.carrier) :
    0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 := by
  have h : IsNontrivialZero (ρ : ℂ) := ρ.property
  exact h.2

private theorem zero_ne_zero_one (ρ : zetaZeroConfig.carrier) :
    (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ) ≠ 1 := by
  obtain ⟨h0, h1⟩ := zeroRe_bounds ρ
  constructor
  · intro heq
    simp [heq] at h0
  · intro heq
    simp [heq] at h1

private theorem zeroTransformDifference {x : ℝ} (hx : 2 ≤ x)
    (ρ : zetaZeroConfig.carrier) :
    paperFT (exponentialRampTest x) (gammaOf ρ) -
        (-1 / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))) =
      ((x : ℂ) ^ ((ρ : ℂ) - 1) + (x : ℂ) ^ (-(ρ : ℂ)) - (x : ℂ)⁻¹) /
        (2 * (ρ : ℂ) * ((ρ : ℂ) - 1)) := by
  obtain ⟨h0, h1⟩ := zero_ne_zero_one ρ
  rw [paperFT_exponentialRampTest hx (gammaOf (ρ : ℂ))
    (by simpa only [gammaOf_transform_parameter] using h0)
    (by simpa only [gammaOf_transform_parameter] using h1),
    gammaOf_transform_parameter, ← sub_div]
  congr 1
  ring

private theorem zeroTransformDifference_norm {x b : ℝ} (hx : 2 ≤ x)
    (ρ : zetaZeroConfig.carrier)
    (hρ₁ : (ρ : ℂ).re - 1 ≤ b) (hρ₂ : -(ρ : ℂ).re ≤ b) (hb : -1 ≤ b) :
    ‖paperFT (exponentialRampTest x) (gammaOf ρ) -
      (-1 / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1)))‖ ≤
      (3 / 2 : ℝ) * (1 / ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖) * x ^ b := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hA : ‖(x : ℂ) ^ ((ρ : ℂ) - 1)‖ ≤ x ^ b := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hρ₁
  have hB : ‖(x : ℂ) ^ (-(ρ : ℂ))‖ ≤ x ^ b := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hρ₂
  have hC : ‖(x : ℂ)⁻¹‖ ≤ x ^ b := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hb
  have hD :
      ‖(x : ℂ) ^ ((ρ : ℂ) - 1) + (x : ℂ) ^ (-(ρ : ℂ)) - (x : ℂ)⁻¹‖ ≤ 3 * x ^ b := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le ((x : ℂ) ^ ((ρ : ℂ) - 1)) ((x : ℂ) ^ (-(ρ : ℂ)))]
  rw [zeroTransformDifference hx ρ, norm_div, show (2 : ℂ) * (ρ : ℂ) * ((ρ : ℂ) - 1) =
    2 * ((ρ : ℂ) * ((ρ : ℂ) - 1)) by ring, norm_mul, Complex.norm_two]
  calc
    _ ≤ (3 * x ^ b) / (2 * ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖) :=
      div_le_div_of_nonneg_right hD (by positivity)
    _ = _ := by ring

private theorem zeroTermLimit_norm (ρ : zetaZeroConfig.carrier) :
    ‖-(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))‖ =
      (1 / 2 : ℝ) * zeroRampWeight ρ := by
  rw [zeroRampWeight, norm_div, norm_neg, Complex.norm_natCast,
    show (2 : ℂ) * (ρ : ℂ) * ((ρ : ℂ) - 1) =
      2 * ((ρ : ℂ) * ((ρ : ℂ) - 1)) by ring, norm_mul, Complex.norm_two]
  ring

private theorem zeroTermDifference_norm {x b : ℝ} (hx : 2 ≤ x)
    (ρ : zetaZeroConfig.carrier)
    (hρ₁ : (ρ : ℂ).re - 1 ≤ b) (hρ₂ : -(ρ : ℂ).re ≤ b) (hb : -1 ≤ b) :
    ‖(zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ) -
      (-(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1)))‖ ≤
      (3 / 2 : ℝ) * zeroRampWeight ρ * x ^ b := by
  rw [show -(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1)) =
      (zetaZeroConfig.mult ρ : ℂ) * (-1 / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))) by ring,
    ← mul_sub, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (zetaZeroConfig.mult ρ : ℝ) *
        ((3 / 2 : ℝ) * (1 / ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖) * x ^ b) :=
      mul_le_mul_of_nonneg_left (zeroTransformDifference_norm hx ρ hρ₁ hρ₂ hb)
        (Nat.cast_nonneg _)
    _ = _ := by unfold zeroRampWeight; ring

private theorem zeroTerm_norm {x : ℝ} (hx : 2 ≤ x) (ρ : zetaZeroConfig.carrier) :
    ‖(zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ)‖ ≤
      2 * zeroRampWeight ρ := by
  obtain ⟨h0, h1⟩ := zeroRe_bounds ρ
  let v := -(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))
  have hdiff := zeroTermDifference_norm hx ρ (b := 0) (by linarith) (by linarith) (by norm_num)
  have hv : ‖v‖ = (1 / 2 : ℝ) * zeroRampWeight ρ := zeroTermLimit_norm ρ
  have h := norm_add_le
    ((zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ) - v) v
  rw [sub_add_cancel] at h
  rw [Real.rpow_zero, mul_one] at hdiff
  change ‖(zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ) - v‖ ≤ _
    at hdiff
  rw [hv] at h
  linarith

private theorem zeroTest_terms_summable {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun ρ : zetaZeroConfig.carrier =>
      ‖(zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (zeroTerm_norm hx)
    (summable_zeroRampWeight.mul_left 2)

private theorem zeroTestLimit_terms_summable :
    Summable (fun ρ : zetaZeroConfig.carrier =>
      ‖-(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))‖) := by
  simpa only [zeroTermLimit_norm] using summable_zeroRampWeight.mul_left (1 / 2 : ℝ)

theorem zeroTestSum_sub_limit_le {x : ℝ} (hx : 2 ≤ x) :
    ‖zeroTestSum x - zeroTestLimit‖ ≤
      (3 / 2 : ℝ) * zeroRampWeightSum * x ^ (displacement - 1 / 2) := by
  have hdiff (ρ : zetaZeroConfig.carrier) :=
    zeroTermDifference_norm hx ρ (b := displacement - 1 / 2)
      (by linarith [(abs_le.mp (displacement_bound _ ρ.property)).2])
      (by linarith [(abs_le.mp (displacement_bound _ ρ.property)).1])
      (by linarith [displacement_nonneg])
  have hMajor := (summable_zeroRampWeight.mul_left (3 / 2 : ℝ)).mul_right
    (x ^ (displacement - 1 / 2))
  have hSum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff hMajor
  unfold zeroTestSum zeroTestLimit zeroRampWeightSum
  rw [← (zeroTest_terms_summable hx).of_norm.tsum_sub zeroTestLimit_terms_summable.of_norm]
  refine (norm_tsum_le_tsum_norm hSum).trans ?_
  simpa only [tsum_mul_right, tsum_mul_left] using hSum.tsum_le_tsum hdiff hMajor

private theorem tendsto_cpow_real_base_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ z) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := tendsto_rpow_neg_atTop (neg_pos.mpr hz)
  rw [neg_neg] at h
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (Iio_mem_nhds hε)] with x hx hlt
  simpa only [dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hx] using hlt

theorem zeroTestSum_tendsto_limit : Tendsto zeroTestSum atTop (𝓝 zeroTestLimit) := by
  unfold zeroTestSum zeroTestLimit
  refine tendsto_tsum_of_dominated_convergence
    (summable_zeroRampWeight.mul_left 2) ?_ ?_
  · intro ρ
    obtain ⟨h0, h1⟩ := zeroRe_bounds ρ
    obtain ⟨hρ0, hρ1⟩ := zero_ne_zero_one ρ
    have hA := tendsto_cpow_real_base_zero (z := (ρ : ℂ) - 1)
      (by simpa using sub_neg.mpr h1)
    have hB := tendsto_cpow_real_base_zero (z := -(ρ : ℂ)) (by simpa using neg_neg_of_pos h0)
    have hC : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Complex.cpow_neg_one] using
        tendsto_cpow_real_base_zero (z := -1) (by norm_num)
    have hOne : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht := ((hA.add hB).sub (hC.add hOne)).div_const
      (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))
    have hw := ht.const_mul (zetaZeroConfig.mult ρ : ℂ)
    have hu := hw.congr' (show ∀ᶠ x : ℝ in atTop,
        (zetaZeroConfig.mult ρ : ℂ) *
          (((x : ℂ) ^ ((ρ : ℂ) - 1) + (x : ℂ) ^ (-(ρ : ℂ)) -
            ((x : ℂ)⁻¹ + 1)) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))) =
          (zetaZeroConfig.mult ρ : ℂ) * paperFT (exponentialRampTest x) (gammaOf ρ) from by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [paperFT_exponentialRampTest hx (gammaOf (ρ : ℂ))
        (by simpa only [gammaOf_transform_parameter] using hρ0)
        (by simpa only [gammaOf_transform_parameter] using hρ1),
        gammaOf_transform_parameter, add_comm ((x : ℂ)⁻¹) 1])
    have hlimit : (zetaZeroConfig.mult ρ : ℂ) * ((0 + 0 - (0 + 1)) /
        (2 * (ρ : ℂ) * ((ρ : ℂ) - 1))) =
        -(zetaZeroConfig.mult ρ : ℂ) / (2 * (ρ : ℂ) * ((ρ : ℂ) - 1)) := by ring
    rwa [hlimit] at hu
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact zeroTerm_norm hx

private theorem archTransformDifference {x : ℝ} (hx : 2 ≤ x) (r : ℝ) :
    paperFT (exponentialRampTest x) (r : ℂ) -
      ((1 / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ) =
      (((x⁻¹ - 2 * x ^ (-(1 / 2 : ℝ)) * Real.cos (r * Real.log x)) /
        (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ) := by
  rw [paperFT_exponentialRampTest_real_freq hx r]
  push_cast
  ring

private theorem archTransformDifference_norm {x : ℝ} (hx : 2 ≤ x) (r : ℝ) :
    ‖paperFT (exponentialRampTest x) (r : ℂ) -
        ((1 / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ)‖ ≤
      ((3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) / (r ^ 2 + 1 / 4) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hd : 0 < r ^ 2 + 1 / 4 := by positivity
  have hInv : x⁻¹ ≤ x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hCos : |2 * x ^ (-(1 / 2 : ℝ)) * Real.cos (r * Real.log x)| ≤
      2 * x ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * x ^ (-(1 / 2 : ℝ)))]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (r * Real.log x))
      (show 0 ≤ 2 * x ^ (-(1 / 2 : ℝ)) by positivity)
  rw [archTransformDifference hx, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (r ^ 2 + 1 / 4))]
  calc
    _ ≤ (3 * x ^ (-(1 / 2 : ℝ))) / (2 * (r ^ 2 + 1 / 4)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have habs : |x⁻¹ - 2 * x ^ (-(1 / 2 : ℝ)) * Real.cos (r * Real.log x)| ≤
          |x⁻¹| + |2 * x ^ (-(1 / 2 : ℝ)) * Real.cos (r * Real.log x)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le x⁻¹ (2 * x ^ (-(1 / 2 : ℝ)) * Real.cos (r * Real.log x)))
      exact habs.trans (by rw [abs_of_pos (inv_pos.mpr hx0)]; linarith)
    _ = _ := by field_simp [hd.ne'] <;> ring

private theorem archTransform_norm {x : ℝ} (hx : 2 ≤ x) (r : ℝ) :
    ‖paperFT (exponentialRampTest x) (r : ℂ)‖ ≤ 2 / (r ^ 2 + 1 / 4) := by
  have hx1 : 1 ≤ x := by linarith
  have hp : x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
  let c := ((1 / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ)
  have h := norm_add_le (paperFT (exponentialRampTest x) (r : ℂ) - c) c
  rw [sub_add_cancel] at h
  refine h.trans ?_
  have hn : ‖c‖ = (1 / 2) / (r ^ 2 + 1 / 4) := by
    have hd : 0 < r ^ 2 + 1 / 4 := by positivity
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [hd.ne'] <;> ring
  rw [hn]
  have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (3 / 2 : ℝ) by norm_num)) (show 0 ≤ r ^ 2 + 1 / 4 by positivity)
  have hD := archTransformDifference_norm hx r
  change ‖paperFT (exponentialRampTest x) (r : ℂ) - c‖ ≤ _ at hD
  have htwo : (3 / 2 : ℝ) / (r ^ 2 + 1 / 4) + (1 / 2) / (r ^ 2 + 1 / 4) =
      2 / (r ^ 2 + 1 / 4) := by ring
  linarith

private theorem integrable_archTest_norm {x : ℝ} (hx : 2 ≤ x) :
    Integrable (fun r : ℝ => ‖paperFT (exponentialRampTest x) (r : ℂ)‖ * |mu r|) := by
  have hcompact := EF.hasCompactSupport_of_tsupport_subset (exponentialRampTest_support hx)
  have hcont := continuous_paperFT_real
    ((exponentialRampTest_continuous x).integrable_of_hasCompactSupport hcompact)
  refine (integrable_mu_div_quadratic.const_mul 2).mono'
    (hcont.norm.mul gammaFacts.smooth.continuous.abs).aestronglyMeasurable ?_
  filter_upwards with r
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 / (r ^ 2 + 1 / 4) * |mu r| :=
      mul_le_mul_of_nonneg_right (archTransform_norm hx r) (abs_nonneg _)
    _ = _ := by ring

private theorem integrable_archTest {x : ℝ} (hx : 2 ≤ x) :
    Integrable (fun r : ℝ => paperFT (exponentialRampTest x) (r : ℂ) * (mu r : ℂ)) := by
  have hcompact := EF.hasCompactSupport_of_tsupport_subset (exponentialRampTest_support hx)
  have hcont := continuous_paperFT_real
    ((exponentialRampTest_continuous x).integrable_of_hasCompactSupport hcompact)
  refine (integrable_archTest_norm hx).mono'
    (hcont.mul (Complex.continuous_ofReal.comp gammaFacts.smooth.continuous)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun r => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem integrable_archTestLimit :
    Integrable (fun r : ℝ => ((mu r / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ)) := by
  refine (integrable_mu_div_quadratic.const_mul (1 / 2)).mono'
    (Complex.continuous_ofReal.comp (gammaFacts.smooth.continuous.div
      (by fun_prop) (by intro r; positivity))).aestronglyMeasurable ?_
  filter_upwards with r
  have hd : 0 < r ^ 2 + 1 / 4 := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ 2 * (r ^ 2 + 1 / 4) by positivity)]
  exact le_of_eq (by field_simp [hd.ne'] <;> ring)

theorem archTestIntegral_sub_limit_le {x : ℝ} (hx : 2 ≤ x) :
    ‖archTestIntegral x - archTestLimit‖ ≤
      (3 / 2 : ℝ) * muQuadraticMass * x ^ (-(1 / 2 : ℝ)) := by
  unfold archTestIntegral archTestLimit muQuadraticMass
  rw [← integral_sub (integrable_archTest hx) integrable_archTestLimit]
  refine (norm_integral_le_integral_norm _).trans ?_
  let C : ℝ := (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))
  calc
    _ ≤ ∫ r : ℝ, C * (|mu r| / (r ^ 2 + 1 / 4)) := by
      refine integral_mono ((integrable_archTest hx).sub integrable_archTestLimit).norm
        (integrable_mu_div_quadratic.const_mul C) ?_
      intro r
      have heq : paperFT (exponentialRampTest x) (r : ℂ) * (mu r : ℂ) -
          ((mu r / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ) =
          (paperFT (exponentialRampTest x) (r : ℂ) -
            ((1 / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ)) * (mu r : ℂ) := by
        push_cast
        ring
      change ‖paperFT (exponentialRampTest x) (r : ℂ) * (mu r : ℂ) -
        ((mu r / (2 * (r ^ 2 + 1 / 4)) : ℝ) : ℂ)‖ ≤ C * (|mu r| / (r ^ 2 + 1 / 4))
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ (C / (r ^ 2 + 1 / 4)) * |mu r| :=
          mul_le_mul_of_nonneg_right (archTransformDifference_norm hx r) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; dsimp [C]; ring

theorem archTestIntegral_tendsto_limit : Tendsto archTestIntegral atTop (𝓝 archTestLimit) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
    ((3 / 2 : ℝ) * muQuadraticMass)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop (2 : ℝ), h.eventually (Iio_mem_nhds hε)] with x hx hlt
  rw [dist_eq_norm]
  exact (archTestIntegral_sub_limit_le hx).trans_lt hlt

/-- The exact normalized literal ramp formula, with the native linear center. -/
theorem literalG_div_eq_exponentialEF {x : ℝ} (hx : 2 ≤ x) :
    literalG x / x = 1 + Real.eulerMascheroniConstant - Real.log x / x +
      (archTestIntegral x - zeroTestSum x).re := by
  have hx0 : 0 < x := by linarith
  have hk := exponentialRampTest_continuous x
  have hkc := EF.hasCompactSupport_of_tsupport_subset (exponentialRampTest_support hx)
  have hz : Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) * ‖paperFT (exponentialRampTest x) (gammaOf ρ)‖) := by
    simpa only [norm_mul, Complex.norm_natCast] using zeroTest_terms_summable hx
  have hEF := (EF_lit_of_continuous_compact_with_dominators hk hkc hz
    (integrable_archTest_norm hx)).2
  change zeroTestSum x = EF.literatureRHS (exponentialRampTest x) at hEF
  rw [literatureRHS_eq_dictionaryChannels, dictionaryPoleRHS,
    exponentialRampTest_pole_sum hx, dictionaryPrimeRHS, exponentialRampTest_prime_sum hx,
    dictionaryArchRHS, EF.gamma_term] at hEF
  change zeroTestSum x = _ + _ + archTestIntegral x at hEF
  have hRe := congrArg Complex.re hEF
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_re] at hRe ⊢
  have hsum :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n *
        (1 / (n : ℝ) - 1 / x)) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - 1)) / x := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt ((Finset.mem_Icc.mp hn).1))
    field_simp [hx0.ne']
    <;> ring
  rw [hsum] at hRe
  have hnormalize :
      literalG x / x =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - 1)) / x -
          Real.log x + (1 + Real.eulerMascheroniConstant) := by
    unfold literalG
    field_simp [hx0.ne']
    <;> ring
  rw [hnormalize]
  ring_nf at hRe ⊢
  linarith

end Zeta23.OPICATerminal.LiteralRampBound



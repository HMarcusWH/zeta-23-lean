import Zeta23.Step4Compression.Native.ExactPrefixEnergy.StepIntegral
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.LinearCombination

/-!
# First-order Euler–Maclaurin supplier for the native Mellin identity

This standalone extraction retains the mathematical proofs from
`Zeta23/OPICAFollowup/ProfileEulerMaclaurin.lean` at sealed commit
`96555f1f47974e1844dbc74b44d289c1f386f297`, blob
`3de2243c14159d56ad109b644bcdd487073cb4a7`, SHA256
`c4ee9e0c04d0f7c53b26c92dee78287800e6ddd331377832cb8b271885441c8b`.
Only the namespace/imports and unused higher-order Bernoulli declarations are
changed. The upstream file is not modified or imported. Every external supplier
is Mathlib; no zero exclusion, RH endpoint, or asymptotic source estimate enters.

The retained chain starts from actual finite Abel sums, identifies the complete
Bernoulli integral on Re s > 1, proves its holomorphy on Re s > 0, and continues
the identity on the explicit star-convex domain. The totalized value of zeta at
1 is never used as the value of its removable product.
-/

noncomputable section
open Set MeasureTheory Filter Complex
open scoped Topology

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy.MellinFoundation

/-- The actual right-continuous first Bernoulli function. -/
def bernoulliOneRight (x : ℝ) : ℝ := Int.fract x - 1 / 2

def rightPowerSum (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s)

lemma measurable_bernoulliOneRight : Measurable bernoulliOneRight := by
  unfold bernoulliOneRight
  fun_prop

lemma abs_bernoulliOneRight_le (x : ℝ) : |bernoulliOneRight x| ≤ 1 := by
  unfold bernoulliOneRight
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]
  constructor <;> linarith

lemma hasDerivAt_cpow_neg (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
  by_cases hs : s = 0
  · subst hs
    simp only [neg_zero, Complex.cpow_zero, zero_mul]
    exact hasDerivAt_const t 1
  · exact hasDerivAt_ofReal_cpow_const ht.ne' (neg_ne_zero.mpr hs)

lemma sum_Icc_zero_ite (m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, (if k = 0 then (0 : ℂ) else 1) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp

lemma sum_Icc_zero_mul_ite (m : ℕ) (g : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 0 m, g k * (if k = 0 then (0 : ℂ) else 1) = ∑ k ∈ Finset.Icc 1 m, g k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le m), Finset.sum_cons]
  simp only [if_true, mul_zero, zero_add]
  rw [show Finset.Ioc 0 m = Finset.Icc 1 m by ext k; simp; omega]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [if_neg (by simp at hk; omega), mul_one]

lemma natFloor_eq_bernoulli {t : ℝ} (ht : 0 ≤ t) :
    ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - 1 / 2 - (bernoulliOneRight t : ℂ) := by
  have hz : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor ht
  have h : ((⌊t⌋₊ : ℕ) : ℝ) = t - 1 / 2 - bernoulliOneRight t := by
    have h' : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by rw [← hz]; norm_cast
    unfold bernoulliOneRight Int.fract
    rw [h']; ring
  have := congrArg Complex.ofReal h
  push_cast at this
  exact this

lemma continuousOn_cpow_Ici (c : ℂ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ c) (Ici a) := fun _ ht =>
  ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (ha.trans_le ht))).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

lemma measurable_cpow_real (c : ℂ) : Measurable (fun t : ℝ => (t : ℂ) ^ c) :=
  Complex.measurable_ofReal.pow_const c

/-- Step 1 (Abel summation): the exact first-order identity for every x ≥ 1. -/
theorem rightPowerSum_abel {s : ℂ} (hs : s ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    rightPowerSum s x = (x : ℂ) ^ (1 - s) / (1 - s) - s / (1 - s) - 1 / 2 -
      (bernoulliOneRight x : ℂ) * (x : ℂ) ^ (-s) -
        s * ∫ t in Ioc 1 x, (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) with hf
  have hderiv (t : ℝ) (ht : 0 < t) : deriv f t = -s * (t : ℂ) ^ (-s - 1) :=
    (hasDerivAt_cpow_neg s ht).deriv
  have hdiff : ∀ t ∈ Icc 1 x, DifferentiableAt ℝ f t := fun t ht =>
    (hasDerivAt_cpow_neg s (lt_of_lt_of_le one_pos ht.1)).differentiableAt
  have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Icc 1 x) :=
    (continuousOn_cpow_Ici _ one_pos).mono Icc_subset_Ici_self
  have hc0 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Icc 1 x) :=
    (continuousOn_cpow_Ici _ one_pos).mono Icc_subset_Ici_self
  have hint : IntegrableOn (deriv f) (Icc 1 x) :=
    ((hc1.const_smul (-s)).integrableOn_Icc).congr_fun (fun t ht => by
      rw [hderiv t (lt_of_lt_of_le one_pos ht.1)]; rfl) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ (fun k => if k = 0 then (0 : ℂ) else 1) rfl x hdiff hint
  rw [sum_Icc_zero_mul_ite, sum_Icc_zero_ite] at habel
  simp_rw [sum_Icc_zero_ite] at habel
  -- the three integrals on Ioc 1 x
  have hfin : volume (Ioc (1 : ℝ) x) < ⊤ := measure_Ioc_lt_top
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioc 1 x) :=
    (hc1.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hI0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioc 1 x) :=
    (hc0.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hB : IntegrableOn (fun t : ℝ => (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioc 1 x) :=
    hI1.bdd_mul (c := 1) (Complex.measurable_ofReal.comp measurable_bernoulliOneRight).aestronglyMeasurable
      (Eventually.of_forall (fun t => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_bernoulliOneRight_le t))
  have hpt : EqOn (fun t => deriv f t * ((⌊t⌋₊ : ℕ) : ℂ))
      (fun t => -s * (t : ℂ) ^ (-s) + (s / 2) * (t : ℂ) ^ (-s - 1) +
        s * ((bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1))) (Ioc 1 x) := by
    intro t ht
    have ht0 : 0 < t := lt_trans one_pos ht.1
    have htt : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
      conv_rhs => rw [show -s = (-s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ (by exact_mod_cast ht0.ne'), Complex.cpow_one]
    simp only
    rw [hderiv t ht0, natFloor_eq_bernoulli ht0.le]
    linear_combination (-s) * htt
  have hA : IntegrableOn (fun t : ℝ => -s * (t : ℂ) ^ (-s) + (s / 2) * (t : ℂ) ^ (-s - 1)) (Ioc 1 x) :=
    (hI0.const_mul _).add (hI1.const_mul _)
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_add hA (hB.const_mul _),
    integral_add (hI0.const_mul _) (hI1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at habel
  -- the two power integrals
  have hJ0 : ∫ t in Ioc 1 x, (t : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    rw [← intervalIntegral.integral_of_le hx, integral_cpow (Or.inr ⟨fun h => hs (by
      linear_combination -h), by simp [Set.uIcc_of_le hx]⟩)]
    rw [show -s + 1 = 1 - s by ring]
    simp only [Complex.ofReal_one, Complex.one_cpow]
  have hJ1 : s * ∫ t in Ioc 1 x, (t : ℂ) ^ (-s - 1) = 1 - (x : ℂ) ^ (-s) := by
    rw [← integral_const_mul, ← intervalIntegral.integral_of_le hx]
    have hF : ∀ t ∈ uIcc 1 x, HasDerivAt (fun y : ℝ => -(y : ℂ) ^ (-s)) (s * (t : ℂ) ^ (-s - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have := (hasDerivAt_cpow_neg s (lt_of_lt_of_le one_pos ht.1)).neg
      exact this.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hc1.const_smul s).intervalIntegrable_of_Icc hx)]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    ring
  have hxx : (x : ℂ) ^ (-s) * (x : ℂ) = (x : ℂ) ^ (1 - s) := by
    conv_rhs => rw [show 1 - s = -s + 1 by ring]
    rw [Complex.cpow_add _ _ (by exact_mod_cast hx0.ne'), Complex.cpow_one]
  have hsum : rightPowerSum s x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k := by
    unfold rightPowerSum; simp [hf]
  rw [hsum, habel, natFloor_eq_bernoulli hx0.le, hJ0]
  simp only [hf]
  have key : s / 2 * ∫ t in Ioc 1 x, (t : ℂ) ^ (-s - 1) = (1 - (x : ℂ) ^ (-s)) / 2 := by
    rw [← hJ1]; ring
  rw [key]
  field_simp
  linear_combination (1 - s) * 2 * hxx

/-! ### Step 2: the Euler–Maclaurin continuation of ζ to Re s > 0 -/

/-- ∫_(1,∞) B₁({t}) t^(-s-1) dt. -/
def zetaBernoulliIntegral (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1)

lemma integrableOn_bounded_mul_cpow {P : ℝ → ℝ} (hP : Measurable P) (hPb : ∀ t, |P t| ≤ 1)
    {w : ℂ} (hw : w.re < -1) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (P t : ℂ) * (t : ℂ) ^ w) (Ioi a) := by
  refine (integrableOn_Ioi_rpow_of_lt hw ha).mono'
    ((Complex.measurable_ofReal.comp hP).mul (measurable_cpow_real w)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun t ht => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans ht)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (ha.trans ht).le _) (hPb t)

lemma tendsto_natCast_cpow_zero {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun N : ℕ => (((N : ℝ)) : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (y := -c.re) (by linarith)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, neg_neg]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hN0]

lemma rightPowerSum_natCast_eq_range {s : ℂ} (hs0 : s ≠ 0) (N : ℕ) :
    rightPowerSum s (N : ℝ) = ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s := by
  unfold rightPowerSum
  rw [Nat.floor_natCast, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]
  simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Complex.cpow_neg, one_div]

/-- On Re s > 1 the continuation formula is the limit of the finite identity. -/
lemma zeta_eq_bernoulli_of_one_lt {s : ℂ} (h : 1 < s.re) :
    riemannZeta s = s / (s - 1) - 1 / 2 - s * zetaBernoulliIntegral s := by
  have hs1 : s ≠ 1 := fun e => by rw [e] at h; simp at h
  have hs0 : s ≠ 0 := fun e => by rw [e] at h; norm_num at h
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsum : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow h]
    exact (Complex.summable_one_div_nat_cpow.mpr h).hasSum
  have hL : Tendsto (fun N : ℕ => rightPowerSum s (N : ℝ)) atTop (𝓝 (riemannZeta s)) := by
    have := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun N => ?_)
    simp only [Function.comp_apply]
    rw [rightPowerSum_natCast_eq_range hs0]
  have hint : IntegrableOn (fun t : ℝ => (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) :=
    integrableOn_bounded_mul_cpow measurable_bernoulliOneRight abs_bernoulliOneRight_le
      (by simp; linarith) one_pos
  have hI := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_natCast_atTop_atTop
  have h1 := tendsto_natCast_cpow_zero (c := 1 - s) (by simp; linarith)
  have h2 := tendsto_natCast_cpow_zero (c := -s) (by simp; linarith)
  have hR : Tendsto (fun N : ℕ => (((N : ℝ)) : ℂ) ^ (1 - s) / (1 - s) - s / (1 - s) - 1 / 2 -
      (-(1 / 2) : ℂ) * (((N : ℝ)) : ℂ) ^ (-s) -
        s * ∫ t in (1 : ℝ)..N, (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1)) atTop
      (𝓝 (0 / (1 - s) - s / (1 - s) - 1 / 2 - (-(1 / 2) : ℂ) * 0 - s * zetaBernoulliIntegral s)) :=
    ((((h1.div_const _).sub tendsto_const_nhds).sub tendsto_const_nhds).sub
      (h2.const_mul _)).sub (hI.const_mul _)
  have heq : ∀ᶠ N : ℕ in atTop, rightPowerSum s (N : ℝ) =
      (((N : ℝ)) : ℂ) ^ (1 - s) / (1 - s) - s / (1 - s) - 1 / 2 -
        (-(1 / 2) : ℂ) * (((N : ℝ)) : ℂ) ^ (-s) -
          s * ∫ t in (1 : ℝ)..N, (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [rightPowerSum_abel hs1 hN', intervalIntegral.integral_of_le hN']
    have hB : bernoulliOneRight (N : ℝ) = -(1 / 2) := by
      unfold bernoulliOneRight; rw [Int.fract_natCast]; ring
    rw [hB]; push_cast; ring
  have := tendsto_nhds_unique hL (hR.congr' (heq.mono fun N hN => hN.symm))
  rw [this]
  field_simp
  ring

/-- The Bernoulli integral is a Mellin transform, holomorphic on Re s > 0. -/
lemma differentiableAt_zetaBernoulliIntegral {s : ℂ} (h0 : 0 < s.re) :
    DifferentiableAt ℂ zetaBernoulliIntegral s := by
  set g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun t => (bernoulliOneRight t : ℂ)) with hg
  have hgm : Measurable g :=
    (Complex.measurable_ofReal.comp measurable_bernoulliOneRight).indicator measurableSet_Ioi
  have hgb : ∀ t, ‖g t‖ ≤ 1 := fun t => by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [hg, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
      exact abs_bernoulliOneRight_le t
    · rw [hg, Set.indicator_of_notMem ht, norm_zero]; exact zero_le_one
  have heq : zetaBernoulliIntegral = fun z => mellin g (-z) := by
    funext z
    unfold zetaBernoulliIntegral mellin
    have hpt : (fun t : ℝ => (t : ℂ) ^ (-z - 1) • g t) =
        (Ioi (1 : ℝ)).indicator (fun t => (bernoulliOneRight t : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · rw [hg, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      · rw [hg, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
    rw [hpt, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]
  rw [heq]
  have hloc : LocallyIntegrableOn g (Ioi 0) := by
    refine (locallyIntegrable_iff.mpr (fun K hK => ?_)).locallyIntegrableOn _
    exact Measure.integrableOn_of_bounded (M := 1) hK.measure_lt_top.ne hgm.aestronglyMeasurable
      (Eventually.of_forall (fun t => hgb t))
  have htop : g =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun x => by
      simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hgb x))
  have hbot : g =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-((-s).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    rw [hg, Set.indicator_of_notMem (fun h : x ∈ Ioi (1 : ℝ) => by
      simp only [mem_Ioi] at h; linarith [hx.2]), norm_zero, zero_mul]
  have hM := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := 0) (b := (-s).re - 1) hloc htop
    (by simp; linarith) hbot (by linarith)
  exact hM.comp s differentiableAt_id.neg

/-- The continuation domain: Re z > 0 minus the ray [1, ∞). It is star-convex about 1/2. -/
def zetaContinuationDomain : Set ℂ := {z | 0 < z.re ∧ (z.im ≠ 0 ∨ z.re < 1)}

lemma isOpen_zetaContinuationDomain : IsOpen zetaContinuationDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_compl_singleton.preimage Complex.continuous_im).union
      (isOpen_lt Complex.continuous_re continuous_const))

lemma starConvex_zetaContinuationDomain : StarConvex ℝ (1 / 2 : ℂ) zetaContinuationDomain := by
  intro y hy a b ha hb hab
  obtain ⟨hy0, hy1⟩ := hy
  have hre : (a • (1 / 2 : ℂ) + b • y).re = a / 2 + b * y.re := by simp; ring
  have him : (a • (1 / 2 : ℂ) + b • y).im = b * y.im := by simp
  refine ⟨?_, ?_⟩
  · rw [hre]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0] at hab ⊢; simp at hab; rw [hab]; norm_num
    · nlinarith
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · right; rw [hre, ← hb0]; rw [← hb0] at hab; simp at hab; rw [hab]; norm_num
    · rcases hy1 with h | h
      · left; rw [him]; exact mul_ne_zero hb0.ne' h
      · right; rw [hre]; nlinarith

lemma ne_one_of_mem_zetaContinuationDomain {z : ℂ} (hz : z ∈ zetaContinuationDomain) : z ≠ 1 := by
  rintro rfl; rcases hz.2 with h | h <;> simp at h

/-- The Euler–Maclaurin continuation: ζ(s) = s/(s-1) - 1/2 - s ∫_1^∞ B₁({t}) t^(-s-1) dt
for every Re s > 0, s ≠ 1. -/
theorem zeta_eq_bernoulli {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - 1 / 2 - s * zetaBernoulliIntegral s := by
  by_cases hU : s ∈ zetaContinuationDomain
  · set G : ℂ → ℂ := fun z => z / (z - 1) - 1 / 2 - z * zetaBernoulliIntegral z with hG
    have hf : AnalyticOnNhd ℂ riemannZeta zetaContinuationDomain :=
      DifferentiableOn.analyticOnNhd (fun z hz =>
        (differentiableAt_riemannZeta (ne_one_of_mem_zetaContinuationDomain hz)).differentiableWithinAt)
        isOpen_zetaContinuationDomain
    have hGa : AnalyticOnNhd ℂ G zetaContinuationDomain := by
      refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_zetaContinuationDomain
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_mem_zetaContinuationDomain hz)
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => w / (w - 1)) z :=
        DifferentiableAt.div differentiableAt_id (differentiableAt_id.sub_const (1 : ℂ)) hz1
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => w * zetaBernoulliIntegral w) z :=
        differentiableAt_id.mul (differentiableAt_zetaBernoulliIntegral hz.1)
      exact ((hd1.sub_const (1 / 2 : ℂ)).sub hd2).differentiableWithinAt
    have hpre : IsPreconnected zetaContinuationDomain :=
      (starConvex_zetaContinuationDomain.isPathConnected ⟨by norm_num, Or.inr (by norm_num)⟩).isConnected.isPreconnected
    have hz0 : (2 + I : ℂ) ∈ zetaContinuationDomain := ⟨by simp, Or.inl (by simp)⟩
    have hev : riemannZeta =ᶠ[𝓝 (2 + I)] G := by
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [hmem] with z hz
      exact zeta_eq_bernoulli_of_one_lt hz
    exact hf.eqOn_of_preconnected_of_eventuallyEq hGa hpre hz0 hev hU
  · have him : s.im = 0 := by
      by_contra h; exact hU ⟨h0, Or.inl h⟩
    have hre : 1 ≤ s.re := by
      by_contra h; exact hU ⟨h0, Or.inr (lt_of_not_ge h)⟩
    have hre' : 1 < s.re := by
      rcases eq_or_lt_of_le hre with e | e
      · exact absurd (Complex.ext (by simp [← e]) (by simp [him])) h1
      · exact e
    exact zeta_eq_bernoulli_of_one_lt hre'

end Zeta23.Step4Compression.Native.ExactPrefixEnergy.MellinFoundation

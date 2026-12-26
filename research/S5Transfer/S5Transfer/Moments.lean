import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Zeta23.Step4Compression.Native.S5.Moments
open Filter Set MeasureTheory Real
open scoped Topology


/-!
The final moment list from equation (10) of *Cancellation across the sparse S5 sums*.
All uses of a spectral expansion below are explicit hypotheses. This module proves
an implication and does not provide the contour shift.
-/

def horizon (N : ℕ) : ℕ := 4 ^ N
def degree (N : ℕ) : ℕ := (2*N+4)/5
def lastIndex (N : ℕ) : ℕ := (N + N.log2 - 1) / N.log2
def width (N : ℕ) : ℕ := ⌈1000 * Real.sqrt N * log N⌉₊
def finalBlock (N : ℕ) : Finset ℕ :=
  Finset.Icc (lastIndex N - 2*width N) (lastIndex N)
def cutoff (N : ℕ) : ℝ := 1 / (16 * (N : ℝ))
def height (N : ℕ) : ℝ := log (16 * (N : ℝ))

/-- The box has volume one, so pushforward uses no normalization factor. -/
def box (N : ℕ) : Set (Fin N → ℝ) := Icc 0 1

def survival (N : ℕ) (y : ℝ) : ℝ :=
  volume.real (box N ∩ {v | y ≤ 1/2 + ∑ i, v i / (2 * N)})

private theorem box_volume (N : ℕ) : volume (box N) = 1 := by
  simp [box, Real.volume_Icc_pi]

private theorem surv_nonneg (N : ℕ) (y : ℝ) : 0 ≤ survival N y :=
  measureReal_nonneg

private theorem surv_le (N : ℕ) (y : ℝ) : survival N y ≤ 1 := by
  unfold survival
  apply (measureReal_mono inter_subset_left (by rw [box_volume]; simp)).trans
  simp [measureReal_def,box_volume]

private theorem surv_anti (N : ℕ) : Antitone (survival N) := by
  intro y z h
  unfold survival
  refine measureReal_mono ?_ ?_
  · intro v hv
    exact ⟨hv.1,h.trans hv.2⟩
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left)
      (by rw [box_volume]; simp))

/-- Sum of the first n entries with alternating signs, beginning with plus. -/
def alternating : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => f 0 - alternating n (fun i => f (i+1))

theorem alternating_bounds (n : ℕ) (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i) (ha : Antitone f) :
    0 ≤ alternating n f ∧ alternating n f ≤ f 0 := by
  induction n generalizing f with
  | zero => exact ⟨le_rfl, hp 0⟩
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (fun i => f (i+1)) (fun i => hp _)
      (fun _ _ h => ha (Nat.add_le_add_right h 1))
    exact ⟨sub_nonneg.mpr (hi.trans (ha (Nat.zero_le _))), sub_le_self _ lo⟩

def dilate (N j : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  let v := ((k : ℝ) + 1) * y
  if v ≤ 1 then survival N v * (log (1/v) / height N)^j else 0

/-- Only dilations d = 1,...,16N may contribute above the cutoff. -/
def kernel (N j : ℕ) (y : ℝ) : ℝ :=
  if cutoff N ≤ y then alternating (16*N) (dilate N j y) else 0

def averaged (N j : ℕ) (y : ℝ) : ℝ :=
  ∫ u in box N, kernel N j (y * Real.exp (∑ i, u i / Real.sqrt N))

def coeffProb (N k : ℕ) : ℝ :=
  let T := Polynomial.Chebyshev.T ℝ (degree N)
  (-1 : ℝ)^k * (T.comp (1 - 2 * Polynomial.X)).coeff k / T.eval 3

/-- The Chebyshev tail has normalized first entry, including the p₀ correction. -/
def short (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else if n = 1 then 1 else
     (-1 : ℝ)^(n-1) * ∑ k ∈ Finset.Icc n (degree N), coeffProb N k, by simp⟩

private theorem cheby_at_three (m : ℕ) :
    0 < (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval 3 ∧
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval 3 ≤
      (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ, show (m:ℤ)+1+1 = m+2 by ring, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    constructor <;> linarith [ih.1, ih.2]

/-- Evaluation at z = -1 recovers the mass including k = 0. -/
theorem coeffProb_sum (N : ℕ) : ∑ k ∈ Finset.range (degree N + 1), coeffProb N k = 1 := by
  let T := Polynomial.Chebyshev.T ℝ (degree N)
  let q : Polynomial ℝ := 1 - 2 * Polynomial.X
  have hq : q.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have he : (T.comp q).natDegree < degree N + 1 := by
    rw [Polynomial.natDegree_comp, show T.natDegree = degree N by
      simp only [T, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left (degree N) hq).trans_eq (Nat.mul_one _))
  calc
    _ = (T.comp q).eval (-1) / T.eval 3 := by
      rw [Polynomial.eval_eq_sum_range' he, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold coeffProb
      dsimp only [T,q]
      rw [mul_comm]
    _ = 1 := by
      have hq3 : q.eval (-1) = 3 := by norm_num [q]
      rw [Polynomial.eval_comp, hq3, div_self (cheby_at_three (degree N)).1.ne']

/-- Includes the origin correction, even when the degree is zero. -/
theorem short_eq (N n : ℕ) (hn : 0 < n) :
    short N n = (-1 : ℝ)^(n-1) * (∑ k ∈ Finset.Icc n (degree N), coeffProb N k) +
      (if n = 1 then coeffProb N 0 else 0) := by
  by_cases h : n = 1
  · subst n
    have hc := coeffProb_sum N
    have hs : Finset.range (degree N + 1) = insert 0 (Finset.Icc 1 (degree N)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hs, Finset.sum_insert (by simp)] at hc
    change (1:ℝ) = _
    simpa [add_comm] using hc.symm
  · change (if n = 0 then (0:ℝ) else if n = 1 then 1 else
        (-1 : ℝ)^(n-1) * ∑ k ∈ Finset.Icc n (degree N), coeffProb N k) = _
    simp [hn.ne',h]

def shortUnit (N : ℕ) : (ArithmeticFunction ℝ)ˣ :=
  (show IsUnit (short N) from ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    (by change IsUnit (1 : ℝ); exact isUnit_one)).unit

def twist : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then -2 else 0, by simp⟩

def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * log n, by simp⟩

def coefficient (N : ℕ) : ArithmeticFunction ℝ :=
  twist * logWeight (short N) * ↑(shortUnit N)⁻¹ - logWeight twist

def moment (N j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (horizon N),
    coefficient N n * averaged N j ((n : ℝ) / horizon N)

def Equation10 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 3 ≤ N ∧
    ∀ j ∈ finalBlock N, |moment N j| ≤ (horizon N : ℝ) ^ (1/2 + ε)


private theorem scale_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 < cutoff N ∧ cutoff N ≤ 1 ∧ 0 < height N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h : (1:ℝ) < 16 * N := by linarith
  exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith : 0 < (16:ℝ) * N)).mpr h.le, log_pos h⟩

private theorem dilate_nonneg {N : ℕ} (j : ℕ) {y : ℝ} (hN : 1 ≤ N)
    (hy : 0 < y) (k : ℕ) : 0 ≤ dilate N j y k := by
  unfold dilate
  dsimp only
  split_ifs with h
  · have hv : 0 < ((k : ℝ) + 1) * y := by positivity
    exact mul_nonneg (surv_nonneg N _) (pow_nonneg (div_nonneg
      (log_nonneg ((one_le_div hv).mpr h)) (scale_bounds hN).2.2.le) _)
  · exact le_rfl

private theorem dilate_anti {N : ℕ} (j : ℕ) {y : ℝ} (hN : 1 ≤ N)
    (hy : 0 < y) : Antitone (dilate N j y) := by
  intro k l hkl
  have hv : 0 < ((k : ℝ) + 1) * y := by positivity
  have hvw : ((k : ℝ) + 1) * y ≤ ((l : ℝ) + 1) * y :=
    mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hkl) _) hy.le
  by_cases hw : ((l : ℝ) + 1) * y ≤ 1
  · have hp := (scale_bounds hN).2.2
    have hw' := hv.trans_le hvw
    simp only [dilate, hw, hvw.trans hw, ↓reduceIte]
    exact mul_le_mul (surv_anti N hvw)
      (pow_le_pow_left₀ (div_nonneg (log_nonneg ((one_le_div hw').mpr hw)) hp.le)
        (div_le_div_of_nonneg_right (log_le_log (one_div_pos.mpr hw')
          (one_div_le_one_div_of_le hv hvw)) hp.le) j)
      (pow_nonneg (div_nonneg (log_nonneg ((one_le_div hw').mpr hw)) hp.le) _)
      (surv_nonneg _ _)
  · rw [show dilate N j y l = 0 by simp [dilate, hw]]
    exact dilate_nonneg j hN hy k

theorem kernel_bounds {N : ℕ} (j : ℕ) (hN : 1 ≤ N) (y : ℝ) :
    0 ≤ kernel N j y ∧ kernel N j y ≤ 1 := by
  obtain ⟨ha, _, hh⟩ := scale_bounds hN
  unfold kernel
  split_ifs with hy
  · have yp := ha.trans_le hy
    obtain ⟨lo,hi⟩ := alternating_bounds (16*N) _ (dilate_nonneg j hN yp) (dilate_anti j hN yp)
    refine ⟨lo, hi.trans ?_⟩
    simp only [dilate, Nat.cast_zero, zero_add, one_mul]
    split_ifs with h
    · have hlog : log (1/y) ≤ height N := by
        have hle := one_div_le_one_div_of_le ha hy
        rw [cutoff, one_div_one_div] at hle
        exact log_le_log (one_div_pos.mpr yp) hle
      refine (mul_le_of_le_one_left (pow_nonneg
        (div_nonneg (log_nonneg ((one_le_div yp).mpr h)) hh.le) _) (surv_le _ _)).trans ?_
      exact pow_le_one₀ (div_nonneg (log_nonneg ((one_le_div yp).mpr h)) hh.le)
        ((div_le_one hh).mpr hlog)
    · exact zero_le_one
  · exact ⟨le_rfl, zero_le_one⟩

private theorem alternating_measurable (n : ℕ) (f : ℝ → ℕ → ℝ)
    (h : ∀ i, Measurable (fun y => f y i)) :
    Measurable (fun y => alternating n (f y)) := by
  induction n generalizing f with
  | zero => exact measurable_const
  | succ n ih =>
    exact (h 0).sub (ih (fun y i => f y (i+1)) (fun i => h (i+1)))

theorem kernel_measurable (N j : ℕ) : Measurable (kernel N j) := by
  unfold kernel
  refine Measurable.ite (measurableSet_le measurable_const measurable_id)
    (alternating_measurable _ _ ?_) measurable_const
  intro i
  have hv : Measurable (fun y : ℝ => ((i:ℝ)+1) * y) :=
    measurable_const.mul measurable_id
  exact Measurable.ite (measurableSet_le hv measurable_const)
    (((surv_anti N).measurable.comp hv).mul
      (((measurable_const.div hv).log.div measurable_const).pow_const j)) measurable_const

/-- The box integral defining the average uses an integrable function. -/
theorem averaged_integrable {N : ℕ} (j : ℕ) (hN : 1 ≤ N) (y : ℝ) :
    IntegrableOn (fun u : Fin N → ℝ =>
      kernel N j (y * Real.exp (∑ i, u i / Real.sqrt N))) (box N) := by
  have hc : Continuous (fun u : Fin N → ℝ => y * Real.exp (∑ i, u i / Real.sqrt N)) := by
    fun_prop
  refine Measure.integrableOn_of_bounded (M := 1) (by rw [box_volume]; simp)
    ((kernel_measurable N j).comp hc.measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds j hN _).1]
    exact (kernel_bounds j hN _).2

theorem averaged_bounds {N : ℕ} (j : ℕ) (hN : 1 ≤ N) (y : ℝ) :
    0 ≤ averaged N j y ∧ averaged N j y ≤ 1 := by
  unfold averaged
  refine ⟨integral_nonneg (fun _ => (kernel_bounds j hN _).1), ?_⟩
  have hv : volume (box N) ≠ ⊤ := by rw [box_volume]; simp
  refine (setIntegral_mono (averaged_integrable j hN y)
    (integrableOn_const (C := (1:ℝ)) hv) (fun _ => (kernel_bounds j hN _).2)).trans ?_
  simp [measureReal_def, box_volume]

def mellin (N j : ℕ) (s : ℂ) : ℂ :=
  ∫ y in cutoff N..(1 : ℝ), (kernel N j y : ℂ) * (y : ℂ) ^ (s-1)

/-- Uniform in the moment index. The endpoint remains at 1/(16N). -/
theorem mellin_le {N : ℕ} (j : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : s.re = 1/2) :
    ‖mellin N j s‖ ≤ 2 := by
  obtain ⟨ha,ha1,_⟩ := scale_bounds hN
  let r : ℝ := -(1/2)
  have hr : -1 < r := by norm_num [r]
  calc
    _ ≤ ∫ y in cutoff N..(1 : ℝ), y ^ r := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha1
        (Eventually.of_forall fun y hy => ?_) (intervalIntegral.intervalIntegrable_rpow' hr)
      have hy0 := ha.trans hy.1
      obtain ⟨hl,hu⟩ := kernel_bounds j hN y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl,
          Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re,
          hs, show (1:ℝ)/2 - 1 = r by norm_num [r]]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hy0.le _) hu
    _ ≤ 2 := by
      rw [integral_rpow (Or.inl hr), Real.one_rpow]
      have hp := Real.rpow_nonneg ha.le (r+1)
      exact (div_le_iff₀ (show 0 < r + 1 by linarith)).mpr (by dsimp [r] at *; linarith)


/-- For nonzero s this is the transform of one uniform averaging factor. -/
def factor (N : ℕ) (s : ℂ) : ℂ :=
  let c := -s / (Real.sqrt N : ℂ)
  (Complex.exp c - 1) / c

def smoothing (N : ℕ) (s : ℂ) : ℂ := factor N s ^ N

private theorem factor_bounds {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s.re = 1/2) :
    ‖factor N s‖ ≤ 1 ∧ ‖factor N s‖ ≤ 2 * Real.sqrt N / ‖s‖ := by
  let c : ℂ := -s / (Real.sqrt N : ℂ)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := Real.sqrt_pos.mpr hn
  have hc : c.re < 0 := by
    dsimp [c]
    rw [Complex.div_ofReal_re, Complex.neg_re, hs]
    exact div_neg_of_neg_of_pos (by norm_num) hp
  have hc0 : c ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at hc
    exact lt_irrefl _ hc
  change ‖(Complex.exp c - 1) / c‖ ≤ _ ∧ ‖(Complex.exp c - 1) / c‖ ≤ _
  constructor
  · have hi : (∫ x in (0:ℝ)..1, Complex.exp (c * x)) = (Complex.exp c - 1) / c := by
      rw [integral_exp_mul_complex hc0]
      simp
    rw [← hi]
    have hbound : ∀ x ∈ uIoc (0:ℝ) 1, ‖Complex.exp (c * x)‖ ≤ 1 := by
      intro x hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le hx.1.le)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  · have hnum : ‖Complex.exp c - 1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one,Complex.norm_exp]
      linarith [exp_le_one_iff.mpr hc.le]
    rw [norm_div]
    refine (div_le_div_of_nonneg_right hnum (norm_nonneg c)).trans_eq ?_
    dsimp [c]
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_div_eq_mul_div]

/-- Two decaying factors already give an absolutely summable tail
    against a zero counting measure of finite inverse-square mass. -/
theorem smoothing_le {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : s.re = 1/2) :
    ‖smoothing N s‖ ≤ 4 * N / ‖s‖^2 := by
  obtain ⟨hl,hu⟩ := factor_bounds (show 1 ≤ N by omega) hs
  rw [smoothing, norm_pow]
  calc
    _ ≤ ‖factor N s‖^2 := pow_le_pow_of_le_one (norm_nonneg _) hl hN
    _ ≤ (2 * Real.sqrt N / ‖s‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]; norm_num


/-- The carrier, multiplicities and weights have the definitions used in
    Zeta23.Statement and Zeta23.WeilEF.zero_sum_inv_sq. -/
abbrev StripZero := {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}

def mult (ρ : StripZero) : ℕ := (analyticOrderAt riemannZeta ρ.val).toNat

def zeroWeight (ρ : StripZero) : ℝ :=
  (mult ρ : ℝ) / (1 + Complex.normSq ((ρ.val - 1/2) / Complex.I))

def residue (N j : ℕ) (ρ : StripZero) : ℂ :=
  (mult ρ : ℂ) * (1 - (2 : ℂ) ^ (1 - ρ.val)) * (horizon N : ℂ) ^ ρ.val *
    smoothing N ρ.val * mellin N j ρ.val

private theorem on_line (rh : RiemannHypothesis) (ρ : StripZero) : ρ.val.re = 1/2 := by
  refine rh ρ.val ρ.property.1 ?_ ?_
  · rintro ⟨n, he⟩
    have h := ρ.property.2.1
    rw [he] at h
    simp at h
    linarith
  · intro he
    have h := ρ.property.2.2
    rw [he] at h
    simp at h

private theorem twist_le {s : ℂ} (hs : s.re = 1/2) : ‖1 - (2 : ℂ) ^ (1-s)‖ ≤ 3 := by
  apply (norm_sub_le _ _).trans
  have he : ‖(2 : ℂ) ^ (1-s)‖ = (2 : ℝ) ^ ((1-s : ℂ).re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (1-s)
  rw [norm_one, he, Complex.sub_re, Complex.one_re, hs]
  have h : (2 : ℝ) ^ (1 - 1/2 : ℝ) ≤ (2 : ℝ)^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h
  linarith

private theorem denom_le {s : ℂ} (hs : s.re = 1/2) :
    1 + Complex.normSq ((s - 1/2) / Complex.I) ≤ 4 * ‖s‖^2 := by
  rw [← Complex.sq_norm, norm_div, Complex.norm_I, div_one]
  have h₁ := Complex.sq_norm_sub_sq_re (s - 1/2)
  have h₂ := Complex.sq_norm_sub_sq_re s
  norm_num [hs] at h₁ h₂
  nlinarith [sq_nonneg s.im]

private theorem horizon_pos (N : ℕ) : 0 < horizon N := by unfold horizon; positivity

theorem residue_le (rh : RiemannHypothesis) {N : ℕ} (hN : 2 ≤ N) (j : ℕ)
    (ρ : StripZero) :
    ‖residue N j ρ‖ ≤ 96 * (N : ℝ) * (horizon N : ℝ) ^ (1/2 : ℝ) * zeroWeight ρ := by
  have hs := on_line rh ρ
  have hM := mellin_le j (show 1 ≤ N by omega) hs
  have hB := smoothing_le hN hs
  have hp : (0 : ℝ) < horizon N := by exact_mod_cast horizon_pos N
  have hpos : 0 < 1 + Complex.normSq ((ρ.val - 1/2) / Complex.I) :=
    by linarith [Complex.normSq_nonneg ((ρ.val - 1/2) / Complex.I)]
  have hw : 4 * (N : ℝ) / ‖ρ.val‖^2 ≤
      16 * (N : ℝ) / (1 + Complex.normSq ((ρ.val - 1/2) / Complex.I)) := by
    have hd := denom_le hs
    rw [div_le_div_iff₀ (by linarith : 0 < ‖ρ.val‖^2) hpos]
    nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  unfold residue
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (horizon_pos N), hs]
  calc
    _ ≤ (mult ρ : ℝ) * 3 * (horizon N : ℝ) ^ (1/2 : ℝ) *
        (16 * (N : ℝ) / (1 + Complex.normSq ((ρ.val - 1/2) / Complex.I))) * 2 := by
      exact mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (twist_le hs)
          (Nat.cast_nonneg _)) (Real.rpow_nonneg hp.le _)) (hB.trans hw)
          (norm_nonneg _) (by positivity)) hM (norm_nonneg _) (by positivity)
    _ = _ := by unfold zeroWeight; ring


/-- The arithmetic and contour estimate still required from equation (6).
    The exponent gap is fixed before the horizon and the moment index. -/
def Expansion : Prop :=
  ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ j ∈ finalBlock N,
    ‖(moment N j : ℂ) + ∑' ρ : StripZero, residue N j ρ‖ ≤
      C * (horizon N : ℝ) ^ (1/2 - η)

theorem residue_summable (rh : RiemannHypothesis) (hw : Summable zeroWeight)
    {N : ℕ} (hN : 2 ≤ N) (j : ℕ) : Summable (residue N j) := by
  exact (hw.mul_left _).of_norm_bounded (residue_le rh hN j)

theorem residue_sum_le (rh : RiemannHypothesis) (hw : Summable zeroWeight)
    {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    ‖∑' ρ : StripZero, residue N j ρ‖ ≤
      96 * (N : ℝ) * (horizon N : ℝ) ^ (1/2 : ℝ) * ∑' ρ : StripZero, zeroWeight ρ :=
  tsum_of_norm_bounded (hw.hasSum.mul_left _) (residue_le rh hN j)

/-- An O(N√H) bound is enough for the cofinal question. -/
theorem moment_le (rh : RiemannHypothesis) (hw : Summable zeroWeight) (h : Expansion) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ j ∈ finalBlock N,
      |moment N j| ≤ K * N * (horizon N : ℝ) ^ (1/2 : ℝ) := by
  obtain ⟨C,η,hC,hη,he⟩ := h
  refine ⟨C + 96 * ∑' ρ : StripZero, zeroWeight ρ, ?_⟩
  filter_upwards [he, eventually_ge_atTop (2:ℕ)] with N hE hN
  intro j hj
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (1:ℝ) ≤ horizon N := by exact_mod_cast (show 1 ≤ horizon N from horizon_pos N)
  have hrem := (hE j hj).trans (mul_le_mul
    (le_mul_of_one_le_right hC hn)
    (Real.rpow_le_rpow_of_exponent_le hp (sub_le_self _ hη.le))
    (Real.rpow_nonneg (zero_le_one.trans hp) _) (by positivity))
  let Z := ∑' ρ : StripZero, residue N j ρ
  calc
    |moment N j| = ‖((moment N j : ℂ) + Z) - Z‖ := by
      rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖(moment N j : ℂ) + Z‖ + ‖Z‖ := norm_sub_le _ _
    _ ≤ C * N * (horizon N : ℝ) ^ (1/2 : ℝ) +
        96 * N * (horizon N : ℝ) ^ (1/2 : ℝ) * ∑' ρ : StripZero, zeroWeight ρ :=
      add_le_add hrem (residue_sum_le rh hw hN j)
    _ = _ := by ring

private theorem factor_absorbed (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, K * N ≤ (horizon N : ℝ) ^ ε := by
  have hb : (1:ℝ) < 4 ^ ε := Real.one_lt_rpow (by norm_num) hε
  have ht : Tendsto (fun n : ℕ => K * ((n : ℝ) / ((4:ℝ)^ε)^n)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (tendsto_const_nhds (x := K)).mul (tendsto_pow_const_div_const_pow_of_one_lt 1 hb)
  filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with N hN
  change K * ((N : ℝ) / ((4:ℝ)^ε)^N) < 1 at hN
  rw [← mul_div_assoc, div_lt_one (by positivity : 0 < ((4:ℝ)^ε)^N)] at hN
  unfold horizon
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),
    mul_comm (N : ℝ) ε, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
  exact hN.le

/-- All sufficiently large horizons work simultaneously for the entire final block. -/
theorem eventual_bound (rh : RiemannHypothesis) (hw : Summable zeroWeight)
    (h : Expansion) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ finalBlock N,
      |moment N j| ≤ (horizon N : ℝ) ^ (1/2 + ε) := by
  obtain ⟨K,hK⟩ := moment_le rh hw h
  filter_upwards [hK, factor_absorbed K ε hε] with N hN hk
  intro j hj
  have hp : (0 : ℝ) < horizon N := by exact_mod_cast horizon_pos N
  rw [Real.rpow_add hp, mul_comm]
  exact (hN j hj).trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hp.le _))

theorem equation10_of_expansion (rh : RiemannHypothesis) (hw : Summable zeroWeight)
    (h : Expansion) : Equation10 := by
  intro ε hε N₀
  obtain ⟨N,hN,h₃,hj⟩ := ((eventually_ge_atTop N₀).and
    ((eventually_ge_atTop (3 : ℕ)).and (eventual_bound rh hw h ε hε))).exists
  exact ⟨N,hN,h₃,hj⟩

end Zeta23.Step4Compression.Native.S5.Moments
end


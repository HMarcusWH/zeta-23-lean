import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic second-scale estimates for fixed functions. The analytic tail
bounds are explicit inputs. The logarithmic scale is chosen before the coefficient. -/
noncomputable section
open Real Set Filter
namespace Zeta23.Step4Compression.Analytic.GWIN

/-- Fixed-conductor power estimate in the original cutoff variable. -/
def EighthPowerTail (R : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, |R x| ≤ C * x ^ (-(1/8) : ℝ)

/-- A weak fixed-conductor Vinogradov–Korobov bound in logarithmic coordinates. -/
def StretchedExponentialTail (R : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in atTop, |R (exp u)| ≤ exp (-c * u ^ (11/20 : ℝ))

private theorem combine_tails {v w T C D A : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hCD : C + D ≤ exp T) (hA : A ∈ Icc 0 (exp T))
    (hv : |v| ≤ C * exp (-3*T)) (hw : |w| ≤ D * exp (-3*T)) :
    v - A*w ≤ exp (-T) := by
  calc
    v - A*w ≤ |v| + A*|w| := by
      linarith only [le_abs_self v, mul_le_mul_of_nonneg_left (neg_le_abs w) hA.1]
    _ ≤ C*exp (-3*T) + exp T*(D*exp (-3*T)) :=
      add_le_add hv (mul_le_mul hA.2 hw (abs_nonneg _) (exp_pos _).le)
    _ = C*exp (-3*T) + D*exp (-2*T) := by
      rw [show -2*T = T + (-3*T) by ring, exp_add]; ring
    _ ≤ (C+D)*exp (-2*T) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (show -3*T ≤ -2*T by linarith only [hT])) hC) le_rfl
    _ ≤ exp T * exp (-2*T) := mul_le_mul_of_nonneg_right hCD (exp_pos _).le
    _ = exp (-T) := by rw [← exp_add]; congr 1; ring

/-- A common arithmetic second scale works for every allowed coefficient. -/
theorem deterministic_linear_selector {R S : ℝ → ℝ}
    (hr : EighthPowerTail R) (hs : EighthPowerTail S) :
    ∀ᶠ T : ℝ in atTop, 24*T ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      R (exp (24*T)) - A*S (exp (24*T)) ≤ exp (-T) := by
  obtain ⟨C,hC,hr⟩ := hr
  obtain ⟨D,hD,hs⟩ := hs
  have grow : Tendsto (fun T : ℝ => exp (24*T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [grow.eventually hr, grow.eventually hs,
    tendsto_exp_atTop.eventually_ge_atTop (C+D), eventually_ge_atTop (24:ℝ)] with T hv hw hCD ht
  have he : exp (24*T) ^ (-(1/8):ℝ) = exp (-3*T) := by rw [← Real.exp_mul]; congr 1; ring
  rw [he] at hv hw
  refine ⟨⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤T by linarith)]⟩, ?_⟩
  intro A hA
  exact combine_tails (by linarith) hC.le hCD hA hv hw

private theorem stretched_tail_at_square {R : ℝ → ℝ} (h : StretchedExponentialTail R) :
    ∀ᶠ T : ℝ in atTop, |R (exp (T^2))| ≤ exp (-3*T) := by
  obtain ⟨c,hc,h⟩ := h
  have grow : Tendsto (fun T : ℝ => T^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hc' : Tendsto (fun T : ℝ => c*T^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc
  filter_upwards [grow.eventually h,hc'.eventually_ge_atTop 3,eventually_ge_atTop (1:ℝ)] with T hT hg h1
  have h0 : 0 ≤ T := by linarith
  have he : (T^2)^(11/20:ℝ) = T^(1/10:ℝ)*T := by
    calc
      _ = (T^(2:ℝ))^(11/20:ℝ) := by norm_num
      _ = T^((2:ℝ)*(11/20)) := (Real.rpow_mul h0 _ _).symm
      _ = T^((1/10:ℝ)+1) := by norm_num
      _ = _ := by rw [Real.rpow_add_one (by linarith : T ≠ 0)]
  apply hT.trans (Real.exp_le_exp.mpr ?_)
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hg h0]

/-- The quadratic time is sufficient even with subpower error estimates. -/
theorem deterministic_quadratic_selector {R S : ℝ → ℝ}
    (hr : StretchedExponentialTail R) (hs : StretchedExponentialTail S) :
    ∀ᶠ T : ℝ in atTop, T^2 ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      R (exp (T^2)) - A*S (exp (T^2)) ≤ exp (-T) := by
  filter_upwards [stretched_tail_at_square hr,stretched_tail_at_square hs,
    tendsto_exp_atTop.eventually_ge_atTop (1+1:ℝ),eventually_ge_atTop (1:ℝ)] with T hv hw hCD hT
  refine ⟨⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0≤T by linarith)], le_rfl⟩,?_⟩
  intro A hA
  exact combine_tails (by linarith) (by norm_num : (0:ℝ)≤1) hCD hA
    (by simpa using hv) (by simpa using hw)

private theorem abs_residual_of_two_sides {v w A b : ℝ} (hp : v - A*w ≤ b)
    (hn : -v - A*(-w) ≤ b) : |v - A*w| ≤ b := by
  rw [mul_neg] at hn
  exact abs_le.mpr ⟨by linarith only [hn], hp⟩

/-- At the single time 24T the absolute residual is small simultaneously
for all admissible coefficients. -/
theorem deterministic_linear_selector_abs {R S : ℝ → ℝ}
    (hr : EighthPowerTail R) (hs : EighthPowerTail S) :
    ∀ᶠ T : ℝ in atTop, 24*T ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      |R (exp (24*T)) - A*S (exp (24*T))| ≤ exp (-T) := by
  have neg_tail {f : ℝ → ℝ} (h : EighthPowerTail f) : EighthPowerTail (fun x => -f x) := by
    simpa only [EighthPowerTail, abs_neg] using h
  filter_upwards [deterministic_linear_selector hr hs,
    deterministic_linear_selector (neg_tail hr) (neg_tail hs)] with T hp hn
  exact ⟨hp.1, fun A hA => abs_residual_of_two_sides (hp.2 A hA) (hn.2 A hA)⟩

/-- At the single time T² the stretched-exponential tails control the
absolute residual simultaneously for all admissible coefficients. -/
theorem deterministic_quadratic_selector_abs {R S : ℝ → ℝ}
    (hr : StretchedExponentialTail R) (hs : StretchedExponentialTail S) :
    ∀ᶠ T : ℝ in atTop, T^2 ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      |R (exp (T^2)) - A*S (exp (T^2))| ≤ exp (-T) := by
  have neg_tail {f : ℝ → ℝ} (h : StretchedExponentialTail f) :
      StretchedExponentialTail (fun x => -f x) := by
    simpa only [StretchedExponentialTail, abs_neg] using h
  filter_upwards [deterministic_quadratic_selector hr hs,
    deterministic_quadratic_selector (neg_tail hr) (neg_tail hs)] with T hp hn
  exact ⟨hp.1, fun A hA => abs_residual_of_two_sides (hp.2 A hA) (hn.2 A hA)⟩

/-- A signed second-scale choice for just this pair of functions. -/
def FixedPairWindow (R S : ℝ → ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp T),
    ∃ u ∈ Icc T (T^2), R (exp u) - A*S (exp u) ≤ exp (-T)

theorem fixed_pair_window_of_eighth_power {R S : ℝ → ℝ}
    (hr : EighthPowerTail R) (hs : EighthPowerTail S) : FixedPairWindow R S := by
  filter_upwards [deterministic_linear_selector hr hs] with T ht
  exact fun A hA => ⟨24*T,ht.1,ht.2 A hA⟩

theorem fixed_pair_window_of_stretched_exponential {R S : ℝ → ℝ}
    (hr : StretchedExponentialTail R) (hs : StretchedExponentialTail S) : FixedPairWindow R S := by
  filter_upwards [deterministic_quadratic_selector hr hs] with T ht
  exact fun A hA => ⟨T^2,ht.1,ht.2 A hA⟩

theorem first_scale_of_balance {R S : ℝ → ℝ} {s C : ℝ} (hs : 0 < s)
    (win : FixedPairWindow R S) :
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Icc 0 (exp ((10^6:ℝ)*log x)),
      (∀ u ∈ Icc ((10^6:ℝ)*log x) (((10^6:ℝ)*log x)^2),
        R x - R (exp u) + A*S (exp u) ≤ C*x^(-1/2+s)) →
      R x ≤ (C+1)*x^(-1/2+s) := by
  have grow : Tendsto (fun x : ℝ => (10^6:ℝ)*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [grow.eventually win,eventually_ge_atTop (2:ℝ)] with x hw hx A hA hall
  obtain ⟨u,hu,hlen⟩ := hw A hA
  have he : exp (-((10^6:ℝ)*log x)) ≤ x^(-1/2+s) := by
    rw [Real.rpow_def_of_pos (by linarith : 0<x)]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_nonneg (by linarith : 1≤x)
    nlinarith only [hl,mul_nonneg hl hs.le]
  have hr := hall u hu
  calc
    R x = (R x - R (exp u) + A*S (exp u)) + (R (exp u) - A*S (exp u)) := by ring
    _ ≤ C*x^(-1/2+s) + x^(-1/2+s) := add_le_add hr (hlen.trans he)
    _ = _ := by ring

/-- A fixed absolute tail at all second scales supplies the loss incurred by
choosing coefficient zero, with a fixed constant for all first scales. -/
theorem late_second_scale_bound {R : ℝ → ℝ} {s : ℝ} (hs : 0<s) (tail : EighthPowerTail R) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ x : ℝ in atTop, ∀ u ≥ (10^6:ℝ)*log x,
      -R (exp u) ≤ D*x^(-1/2+s) := by
  obtain ⟨D,hD,htail⟩ := tail
  obtain ⟨U,hU⟩ := eventually_atTop.mp (tendsto_exp_atTop.eventually htail)
  have grow : Tendsto (fun x : ℝ => (10^6:ℝ)*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  refine ⟨D,hD,?_⟩
  filter_upwards [grow.eventually_ge_atTop U,eventually_ge_atTop (2:ℝ)] with x hX hx2 u hu
  have hb := hU u (hX.trans hu)
  have he : exp u ^ (-(1/8):ℝ) ≤ x^(-1/2+s) := by
    rw [← Real.exp_mul,Real.rpow_def_of_pos (by linarith : 0<x)]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_nonneg (by linarith : 1≤x)
    nlinarith only [hu,hl,mul_nonneg hl hs.le]
  exact (neg_le_abs _).trans (hb.trans (mul_le_mul_of_nonneg_left he hD.le))

end Zeta23.Step4Compression.Analytic.GWIN

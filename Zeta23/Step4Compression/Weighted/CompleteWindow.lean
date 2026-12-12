import Zeta23.Step4Compression.Weighted.ConditionalTerminal
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Exact positive-energy integral receiver. Adapted from the finite-interval
comparison in OPICAExtractionR1.window_energy_bound, keeping its subtracted
lower endpoint instead of discarding it. No arithmetic upper is called. -/
noncomputable section
open Set Filter MeasureTheory Real
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Principal
open Zeta23Arithmetic.Research.Step4Compression.Common
open Parameters

namespace Zeta23.Step4Compression.Weighted

theorem energy_upper_of_pointwise_premise_complete_window (d : Nat.Primes)
    (_hd : AllowedPrime d) (Y s C : ℝ) (hY : 2≤Y) (hs : 0<s) (hC : 0≤C)
    (hu : ∀ x∈Icc Y (Y^(3/2:ℝ)), primeError (d:ℕ) 18480 x≤C*x^(s-1/2)) :
    weightedEnergy d Y ≤ C^2*(Y^(3*s)-Y^(2*s))/(2*s) ∧
    C^2*(Y^(3*s)-Y^(2*s))/(2*s)≤C^2/(2*s)*Y^(3*s) := by
  have hY0 : 0<Y := by linarith
  have hY1 : 1≤Y := by linarith
  have hle : Y≤Y^(3/2:ℝ) := by
    conv_lhs => rw [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hc := weightedRamp_continuousOn d (v:=Y^(3/2:ℝ)) hY0
  have hfg := positive_density_continuousOn hY0 hc
  have hp : ContinuousOn (fun x : ℝ => C^2*x^(-1+2*s)) (Icc Y (Y^(3/2:ℝ))) :=
    continuousOn_const.mul (fun x hx =>
      (Real.continuousAt_rpow_const x _ (Or.inl (hY0.trans_le hx.1).ne')).continuousWithinAt)
  have hmono : weightedEnergy d Y ≤ ∫ x in Y..Y^(3/2:ℝ), C^2*x^(-1+2*s) := by
    unfold weightedEnergy positiveWindowEnergy
    apply intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hle
      (hfg.intervalIntegrable_of_Icc hle) (hp.intervalIntegrable_of_Icc hle)
    intro x hx
    have hx0 := hY0.trans_le hx.1
    have hr : weightedRamp d x ≤ C*x^(1/2+s) := by
      calc
        _ ≤ x*(C*x^(s-1/2)) := mul_le_mul_of_nonneg_left (hu x hx) hx0.le
        _ = C*(x^(1:ℝ)*x^(s-1/2)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
    have hrmax : max (weightedRamp d x) 0≤C*x^(1/2+s) :=
      max_le hr (mul_nonneg hC (Real.rpow_nonneg hx0.le _))
    have hsq : (max (weightedRamp d x) 0)^2≤(C*x^(1/2+s))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrmax)
        (add_nonneg (le_max_right (weightedRamp d x) 0) (mul_nonneg hC (Real.rpow_nonneg hx0.le (1/2+s))))]
    calc
      _ ≤ (C*x^(1/2+s))^2/x^2 := div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by
        have hpow : (x^(1/2+s:ℝ))^2=x^((1/2+s)*2:ℝ) := by
          rw [Real.rpow_mul hx0.le,Real.rpow_two]
        rw [mul_pow,hpow,mul_div_assoc,← Real.rpow_two x,← Real.rpow_sub hx0,
          show ((1/2+s:ℝ)*2-2)=-1+2*s by ring]
  have hI : (∫ x in Y..Y^(3/2:ℝ), C^2*x^(-1+2*s)) =
      C^2*(Y^(3*s)-Y^(2*s))/(2*s) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1:ℝ)< -1+2*s)),
      show (-1+2*s+1:ℝ)=2*s by ring,mul_div_assoc,
      ← Real.rpow_mul hY0.le,show (3/2:ℝ)*(2*s)=3*s by ring]
  refine ⟨hmono.trans_eq hI,?_⟩
  calc
    _ ≤ C^2*Y^(3*s)/(2*s) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hY0.le _)) (sq_nonneg C)) (by positivity)
    _ = _ := by ring

theorem rh_of_principal_upper_family
    (hs : ∀ β : ℝ, 1/2<β → β<1 → PrincipalWeightedUpper β) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra hn
  have ha : 0<displacement := lt_of_not_ge hn
  let t : ℝ := displacement/2
  have ht : 0<t := by dsimp [t]; linarith
  have ht1 : t<1/2 := by dsimp [t]; linarith [displacement_le_half]
  have h := displacement_le_of_all_cofinal_upper (3*t) (by positivity) (by
    intro d hd
    have hu := (hs (1/2+t) (by linarith) (by linarith) d hd).2
    have he : ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x≤x^(t-1/2) := by
      convert hu using 1 <;> ring
    obtain ⟨B,hB⟩ := eventually_atTop.mp (energy_upper_of_pointwise_premise d hd t ht he)
    refine ⟨1/(2*t),by positivity,fun X=>⟨max (max X 2) B,le_max_left _ _,?_⟩⟩
    rw [one_div_mul_eq_div]
    exact hB _ (le_max_right _ _))
  dsimp [t] at h
  linarith

/-- Exact old parameter conversion with the actual one-sided upper passed in.
Attribution: the parameter construction is adapted from NativePrincipal.lean
(Alpöge/Claude/Anthropic source, Apache-2.0). -/
theorem principal_upper_family_of_parameter_upper (hu : ParameterUpper) :
    ∀ β : ℝ, 1/2<β → β<1 → PrincipalWeightedUpper β := by
  intro β hb hb1 d hd
  have hmod : (d:ℕ)%18480=9239 := by
    have hm : (d:ℕ) ≡ 9239 [MOD 18480] :=
      (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  let ε : ℝ := (β-1/2)/51
  have hε : 0<ε/6 ∧ ε<1/100 := by dsimp [ε]; constructor <;> linarith
  have hexp : 8*ε+(2:ℝ)⁻¹-1≤β-1 := by dsimp [ε]; norm_num <;> linarith
  refine ⟨allowed_prime_facts hd,?_⟩
  filter_upwards [hu P ε hε.1 hε.2,eventually_ge_atTop (1:ℝ)] with x hx hx1
  exact hx.trans (Real.rpow_le_rpow_of_exponent_le hx1 hexp)

end Zeta23.Step4Compression.Weighted

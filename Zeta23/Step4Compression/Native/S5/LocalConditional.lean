import Zeta23.Step4Compression.Native.S5.PrimitiveRates
import Zeta23.Step4Compression.Common.Displacement
import Zeta23.Step4Compression.Common.RateLemmas

noncomputable section
open Real Set Filter
open scoped Topology
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

/-- Cofinal power smallness, at the same actual admissible horizons, implies
cofinal logarithmic upper exponent zero. -/
theorem cofinal_power_smallness_log_upper (D : ℝ→ℝ) (hD : ∀ X,0≤D X)
    (h : ∀ (ε : ℝ), 0 < ε → ∀ B : ℝ, ∃ X ≥ B, admissibleX X ∧ D X ≤ X ^ ε) :
    ∀ (ε : ℝ), 0 < ε → ∀ B : ℝ, ∃ X ≥ B, log (1 + D X) / log X ≤ ε := by
  intro ε hε B
  let δ := ε/2
  obtain ⟨X,hXB,hXa,hDX⟩ := h δ (by dsimp [δ]; linarith)
    (max B (exp (max 1 (2*log 2/ε))))
  have hX0 : 0<X := (exp_pos _).trans_le hXa.1
  have hT : max 1 (2*log 2/ε)≤log X := by
    have hh := Real.log_le_log (exp_pos _) ((le_max_right _ _).trans hXB)
    simpa using hh
  have hT0 : 0<log X := by linarith [(le_max_left (1:ℝ) (2*log 2/ε)).trans hT]
  have hX1 : 1≤X := by simpa [Real.exp_log hX0] using Real.exp_le_exp.mpr hT0.le
  have hp : 1≤X^δ := by
    rw [←Real.rpow_zero X]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [δ]; linarith)
  have hl := Real.log_le_log (by linarith [hD X] : 0<1+D X)
    (show 1+D X≤2*X^δ by linarith)
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX0 _).ne',
    Real.log_rpow hX0] at hl
  have he := (div_le_iff₀ hε).mp ((le_max_right (1:ℝ) (2*log 2/ε)).trans hT)
  refine ⟨X,(le_max_left _ _).trans hXB,(div_le_iff₀ hT0).mpr ?_⟩
  dsimp [δ] at hl
  nlinarith only [hl,he]

private theorem cofinal_log_upper_forces_zero (f : ℝ→ℝ) (a : ℝ)
    (ha : 0≤a) (hRate : Tendsto f atTop (𝓝 a))
    (h : ∀ ε>0,∀ B : ℝ,∃ X≥B,f X≤ε) : a=0 := by
  apply le_antisymm _ ha
  apply cofinal_upper_le_eventual_lower_limit f a 0
  · intro ε hε
    obtain ⟨B,hB⟩ := eventually_atTop.mp
      (hRate.eventually (Ioi_mem_nhds (show a-ε<a by linarith)))
    exact ⟨B,fun X hX=>(hB X hX).le⟩
  · simpa only [zero_add] using h

/-- S5.04d-real: the fixed-order cofinal criterion with every positive real
exponent. The equivalence uses the exact native local quotient rate. -/
theorem rh_iff_local_quotient_cofinal_subpower_real (j : ℕ) (hj : 1≤j) :
    RiemannHypothesis ↔
      ∀ (ε : ℝ), 0 < ε → ∀ B : ℝ, ∃ X ≥ B, admissibleX X ∧ localQuotient j X ≤ X ^ ε := by
  have hRate := local_quotient_exact_rate j hj
  have hD (X : ℝ) : 0≤localQuotient j X :=
    (quotient_l1_nonneg_and_approx j X _).1
  constructor
  · intro hr ε hε B
    have hz := displacement_zero_iff_stock_rh.mpr hr
    rw [hz] at hRate
    have hev := hRate.eventually (Iio_mem_nhds hε)
    obtain ⟨B',hB'⟩ := eventually_atTop.mp
      (hev.and eventually_admissible_X)
    let X := max B B'
    have hX := hB' X (le_max_right _ _)
    have hX0 : 0<X := (Real.exp_pos _).trans_le hX.2.1
    have hT : 4≤log X := by
      simpa only [Real.log_exp] using Real.log_le_log (exp_pos (4:ℝ)) hX.2.1
    have hT0 : 0<log X := by linarith
    have hl := (div_lt_iff₀ hT0).mp hX.1
    have he := Real.exp_le_exp.mpr hl.le
    rw [Real.exp_log (by linarith [hD X]),mul_comm ε (log X),
      ←Real.rpow_def_of_pos hX0] at he
    exact ⟨X,le_max_left _ _,hX.2,by linarith⟩
  · intro h
    apply displacement_zero_iff_stock_rh.mp
    exact cofinal_log_upper_forces_zero _ _ Zeta23.OPICATerminal.displacement_nonneg
      hRate (cofinal_power_smallness_log_upper (localQuotient j) hD h)

/-- The sharper first-order logarithmic criterion. The forward direction
uses the actual O(log log X) bound when displacement is zero. -/
theorem rh_iff_local_quotient_cofinal_subpower_j1_log :
    RiemannHypothesis ↔
      ∀ B : ℝ,∃ X≥B,admissibleX X ∧ localQuotient 1 X≤log X := by
  constructor
  · intro hr B
    have hz := displacement_zero_iff_stock_rh.mpr hr
    obtain ⟨K,hK,h⟩ := local_quotient_upper
    have hlim : Tendsto (fun X : ℝ=>2*K*(log (log X)/log X)) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using
        (tendsto_const_nhds (x:=2*K)).mul
          (log_div_self_atTop_zero.comp Real.tendsto_log_atTop)
    have hev := hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
    obtain ⟨B',hB'⟩ := eventually_atTop.mp (hev.and eventually_admissible_X)
    let X := max B B'
    have hx := hB' X (le_max_right _ _)
    have hX0 : 0<X := (exp_pos _).trans_le hx.2.1
    have hT : 4≤log X := by
      simpa only [Real.log_exp] using Real.log_le_log (exp_pos (4:ℝ)) hx.2.1
    have hT0 : 0<log X := by linarith
    have hwidth : log X-log (firstScale X)=2*log (log X) := by
      unfold firstScale
      rw [Real.log_div hX0.ne' (pow_ne_zero _ hT0.ne'),Real.log_pow]
      ring
    have hbound := (h X hx.2).1
    change localQuotient 1 X≤K*(log X-log (firstScale X))*
      exp (Zeta23.OPICATerminal.displacement*log X) at hbound
    rw [hz,zero_mul,exp_zero,mul_one,hwidth] at hbound
    have hsmall := (div_lt_iff₀ hT0).mp (show (2*K*log (log X))/log X<1 by
      simpa only [mul_div_assoc] using hx.1)
    exact ⟨X,le_max_left _ _,hx.2,by nlinarith only [hbound,hsmall]⟩
  · intro h
    apply displacement_zero_iff_stock_rh.mp
    apply cofinal_log_upper_forces_zero _ _ Zeta23.OPICATerminal.displacement_nonneg
      (local_quotient_exact_rate 1 le_rfl)
    intro ε hε B
    have hlim := (log_rate_polynomial_zero 1 1 (by norm_num)).comp Real.tendsto_log_atTop
    have hlim' : Tendsto (fun X : ℝ=>log (1+log X)/log X) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hlim
    obtain ⟨B',hB'⟩ := eventually_atTop.mp (hlim'.eventually (Iio_mem_nhds hε))
    obtain ⟨X,hXB,hX,hDX⟩ := h (max B B')
    have hT : 4≤log X := by
      simpa only [Real.log_exp] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
    have hD : 0 ≤ localQuotient 1 X :=
      (quotient_l1_nonneg_and_approx 1 X (localRamp 1 X)).1
    have hl := Real.log_le_log (by linarith : 0<1+localQuotient 1 X)
      (by linarith : 1+localQuotient 1 X≤1+log X)
    exact ⟨X,(le_max_left _ _).trans hXB,
      (div_le_div_of_nonneg_right hl (by linarith)).trans
        (hB' X ((le_max_right _ _).trans hXB)).le⟩

end Zeta23.Step4Compression.Native.S5

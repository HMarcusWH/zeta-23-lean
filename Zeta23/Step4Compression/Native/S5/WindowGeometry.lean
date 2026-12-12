import Zeta23.Step4Compression.Native.S5.Targets
import Zeta23.Step4Compression.Common.RateLemmas

noncomputable section
open Set Filter Real
open scoped Topology
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

theorem inner_log_window_support (C C' : ℝ) (hC' : 1<C') (hCC : C'<C) :
    (∀ᶠ T : ℝ in atTop, let s0 := (1/4096:ℝ); let S := T-s0;
      0<S ∧ ∀ t∈Icc (S-C'*log S) S,
        ∀ v∈Icc (-s0) s0, t+v∈Icc (T-C*log T) T) ∧
    Tendsto (fun T : ℝ=>(T-(1/4096:ℝ))/T) atTop (𝓝 1) := by
  let s0 : ℝ := 1/4096
  have hs0 : 0<s0 := by norm_num [s0]
  have hgap : 0<C-C' := sub_pos.mpr hCC
  have hev : ∀ᶠ T : ℝ in atTop, 2*s0/(C-C')≤log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  constructor
  · filter_upwards [hev,eventually_ge_atTop (1+s0)] with T ht hT
    have hS : 0<T-s0 := by linarith
    change 0<T-s0 ∧ ∀ t∈Icc (T-s0-C'*log (T-s0)) (T-s0),
      ∀ v∈Icc (-s0) s0,t+v∈Icc (T-C*log T) T
    refine ⟨hS,fun t ht' v hv=>⟨?_,?_⟩⟩
    have hl := Real.log_le_log hS (by linarith : T-s0≤T)
    have h1 := mul_le_mul_of_nonneg_left hl (by linarith : 0≤C')
    have h2 := (div_le_iff₀ hgap).mp ht
    nlinarith only [ht'.1,hv.1,h1,h2]
    linarith only [ht'.2,hv.2]
  · have h : Tendsto (fun T : ℝ => s0 / T) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto (fun T : ℝ=>1-s0/T) atTop (𝓝 (1:ℝ)) := by
      simpa using tendsto_const_nhds.sub h
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    dsimp [s0]
    field_simp [hT.ne'] <;> ring

theorem long_divisor_cofactor_bound (j m k : ℕ) (X : ℝ)
    (hj : 1≤j) (hX : admissibleX X)
    (hm : cutoff (standardAlpha j) X < m) (hmk : ((m*k:ℕ):ℝ)≤X) :
    (k:ℝ)≤X/((cutoff (standardAlpha j) X+1:ℕ):ℝ) ∧
    X/((cutoff (standardAlpha j) X+1:ℕ):ℝ)≤
      X^(standardAlpha j)*(log X)^(2*(1-standardAlpha j)) := by
  obtain ⟨hX4,hA⟩ := hX
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX4
  have hT : 0<log X := by
    have hh := Real.log_le_log (Real.exp_pos 4) hX4
    rw [Real.log_exp] at hh
    linarith
  let α := standardAlpha j
  let M := cutoff α X
  have hM : 0<((M+1:ℕ):ℝ) := by positivity
  have hm' : ((M+1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  constructor
  · apply (le_div_iff₀ hM).2
    have h := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg k : (0:ℝ)≤k)
    push_cast at hmk
    nlinarith only [h,hmk]
  · have hA0 : 0 < firstScale X := by linarith
    have hpow : 0<(firstScale X)^(1-α) := Real.rpow_pos_of_pos hA0 _
    have hfloor : (firstScale X)^(1-α)<((M+1:ℕ):ℝ) := by
      dsimp [M,cutoff]
      simpa only [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (firstScale X ^ (1 - α))
    calc
      X/((M+1:ℕ):ℝ)≤X/(firstScale X)^(1-α) :=
        div_le_div_of_nonneg_left hX0.le hpow hfloor.le
      _ = _ := by
        dsimp [firstScale]
        rw [Real.div_rpow hX0.le (sq_nonneg _),← Real.rpow_two (log X),
          ← Real.rpow_mul hT.le]
        calc
          X / (X^(1-α) / (log X)^(2*(1-α))) =
              (X / X^(1-α)) * (log X)^(2*(1-α)) := by
            simp only [div_div_eq_mul_div, div_mul_eq_mul_div]
          _ = X^α * (log X)^(2*(1-α)) := by
            congr 1
            calc
              X / X^(1-α) = X^(1:ℝ) / X^(1-α) := by rw [Real.rpow_one]
              _ = X^α := by rw [← Real.rpow_sub hX0]; congr 1; ring

end Zeta23.Step4Compression.Native.S5

import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.Step4Compression.Common.Displacement

noncomputable section
open Zeta23.OPICATerminal Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5Prefix

/-- Optimize the two paid exponents, with alpha fixed before choosing
the cofinal horizon. The cofinal-to-exponent transfer is a separate premise. -/
theorem optimized_cutoff_confinement (a θ : ℝ) (j : ℕ)
    (ha : 0≤a) (ha1 : a≤1/2) (hθ : 0≤θ) (hθ1 : θ<1) (hj : 1≤j)
    (h : ∀ α : ℝ,0<α → α<1 →
      a≤ max (max 0 (1/2-2*(j:ℝ)*α)) (θ*a+α/2)) :
    a≤1/(2*(1+4*(j:ℝ)*(1-θ))) := by
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  let α : ℝ := (1/2-θ*a)/(2*(j:ℝ)+1/2)
  have hd : 0<2*(j:ℝ)+1/2 := by linarith
  have hta : θ*a<1/2 := by
    have h1 := mul_le_mul_of_nonneg_left ha1 hθ
    nlinarith
  have hα : 0<α := div_pos (sub_pos.mpr hta) hd
  have hα1 : α<1 := by
    dsimp [α]
    apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_nonneg hθ ha]
  have he : α*(2*(j:ℝ)+1/2)=1/2-θ*a := by
    dsimp [α]
    exact div_mul_cancel₀ _ hd.ne'
  have heq : 1/2-2*(j:ℝ)*α=θ*a+α/2 := by nlinarith only [he]
  have hp : 0≤θ*a+α/2 := by positivity
  have hh := h α hα hα1
  rw [heq,max_eq_right hp,max_self] at hh
  have hαlower : 2*(1-θ)*a≤α := by nlinarith only [hh]
  have hmul := mul_le_mul_of_nonneg_right hαlower hd.le
  rw [he] at hmul
  have hθp : 0 < 1-θ := sub_pos.mpr hθ1
  have hfinal : a*(2*(1+4*(j:ℝ)*(1-θ)))≤1 := by nlinarith only [hmul]
  exact (le_div_iff₀ (by positivity : 0<2*(1+4*(j:ℝ)*(1-θ)))).mpr hfinal

/-- The all-fixed-alpha optimized consequence. This theorem only receives
the already justified paid-exponent inequalities, not the actual prefix
supplier. -/
theorem rh_of_unbounded_optimized_confinement (θ : ℝ) (hθ : 0≤θ) (hθ1 : θ<1)
    (hs : ∀ J : ℕ, ∃ j : ℕ,max 1 J≤j ∧
      ∀ α : ℝ,0<α → α<1 →
        displacement≤ max (max 0 (1/2-2*(j:ℝ)*α))
          (θ*displacement+α/2)) : RiemannHypothesis := by
  apply (displacement_zero_iff_stock_rh).mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra! ha
  have hθp : 0 < 1-θ := sub_pos.mpr hθ1
  have hden : 0<8*(1-θ)*displacement := by positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/(8*(1-θ)*displacement))
  obtain ⟨j,hj,h⟩ := hs J
  have hj1 : 1≤j := (le_max_left _ _).trans hj
  have hJj : (J:ℝ)≤j := by exact_mod_cast (le_max_right _ _).trans hj
  have hsmall : 1< (j:ℝ)*(8*(1-θ)*displacement) :=
    (div_lt_iff₀ hden).mp (hJ.trans_le hJj)
  have hh := optimized_cutoff_confinement displacement θ j
    displacement_nonneg displacement_le_half hθ hθ1 hj1 h
  have hpos : 0<2*(1+4*(j:ℝ)*(1-θ)) := by positivity
  have hh' := (le_div_iff₀ hpos).mp hh
  nlinarith only [hh',hsmall,ha]

end Zeta23.Step4Compression.Native.S5Prefix

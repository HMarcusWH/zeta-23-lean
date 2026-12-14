module

public import Zeta23.Step4Compression.Analytic.Perron.RampHorizontals
public import Zeta23.Step4Compression.Analytic.Perron.FiniteStripGrowth

/-! A Landau disc separated from the chosen ordinate controls a whole
horizontal, up to and including Re(s)=1/2. -/
public section
noncomputable section
open Real Complex Finset Set Filter MeasureTheory
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.Perron

/-- A logarithm of the height is bounded by four times its square root. -/
theorem log_abs_three_le {t : ℝ} (ht : 6≤t) : Real.log (t+3) ≤ 4*Real.sqrt t := by
  have hh := Real.log_le_rpow_div (by linarith : 0≤t+3) (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at hh
  have h := Real.sq_sqrt (show 0≤t+3 by linarith)
  have h' := Real.sq_sqrt (show 0≤t by linarith)
  nlinarith [Real.sqrt_nonneg t,Real.sqrt_nonneg (t+3)]

theorem separated_partial_fraction {f D : ℂ → ℂ} {m : ℂ → ℕ} {C Q B T : ℝ}
    (hC : 0≤C) (hQ : 1≤Q) (hB : 1≤B) (ht : 6≤T)
    (pf : ∀ t : ℝ, 6≤|t| → ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | f ρ = 0}) ∧
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ C*Real.log (Q*(|t|+3)) ∧
      ∀ s ∈ Metric.closedBall (2 + t*I) (3/2), f s ≠ 0 →
        ‖D s - ∑ ρ ∈ Z, (m ρ : ℂ)/(s-ρ)‖ ≤ C*Real.log (Q*(|t|+3)))
    (far : ∀ z : ℂ, 0<z.re → z≠1 → f z=0 → 1/(B*Real.sqrt T) ≤ |T-abs z.im|)
    {s : ℂ} (him : |s.im|=T) (hlo : 1/2≤s.re) (hhi : s.re≤2) :
    f s≠0 ∧ ‖D s‖ ≤ (1+B)*(4*C*(Real.log Q+1))*T := by
  have ht' : 6≤|s.im| := by rwa [him]
  have hT : 1≤Real.sqrt T := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hden : 0<B*Real.sqrt T := by positivity
  have hne : f s≠0 := by
    intro hz; have hh := far s (by linarith) (by rintro rfl; norm_num at ht') hz; rw [him,sub_self,abs_zero] at hh
    exact (not_le_of_gt (one_div_pos.mpr hden)) hh
  refine ⟨hne,?_⟩
  obtain ⟨Z,hZ,hm,hpf⟩ := pf s.im ht'
  have hs : s ∈ Metric.closedBall (2+s.im*I) (3/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have e : s-(2+s.im*I) = ((s.re-2:ℝ):ℂ) := by apply Complex.ext <;> simp
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]; linarith
  have hL : C*Real.log (Q*(|s.im|+3)) ≤ (4*C*(Real.log Q+1))*Real.sqrt T := by
    have hh := fixed_log_le hQ ht'
    rw [him] at hh ⊢
    have hl := log_abs_three_le ht
    have hqL : 0≤Real.log Q+1 := by linarith [Real.log_nonneg hQ]
    nlinarith only [mul_le_mul_of_nonneg_left hh hC,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl hqL) hC]
  have hsum : ‖∑ z∈Z, (m z:ℂ)/(s-z)‖ ≤ (B*Real.sqrt T)*((4*C*(Real.log Q+1))*Real.sqrt T) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ z∈Z, (B*Real.sqrt T)*(m z:ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        have hmem : z ∈ (Z:Set ℂ) := hz
        rw [hZ] at hmem
        obtain ⟨hball,hzero⟩ := hmem
        have hpos : 0<z.re := by
          rw [Metric.mem_closedBall,dist_eq_norm] at hball
          have hh := Complex.abs_re_le_norm (z-(2+s.im*I))
          have e : (z-(2+s.im*I)).re=z.re-2 := by simp
          rw [e] at hh
          have := neg_le_abs (z.re-2); linarith
        have hz1 : z≠1 := by
          rintro rfl
          rw [Metric.mem_closedBall,dist_eq_norm] at hball
          have hh := Complex.abs_im_le_norm (1-(2+s.im*I))
          rw [show (1-(2+s.im*I)).im= -s.im by simp,abs_neg] at hh
          linarith
        have hg := far z hpos hz1 hzero
        have h1 := abs_abs_sub_abs_le s.im z.im
        rw [him] at h1
        have h2 := Complex.abs_im_le_norm (s-z)
        rw [sub_im] at h2
        have hgap := hg.trans (h1.trans h2)
        have hnorm := (div_le_iff₀ hden).mp hgap
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (lt_of_lt_of_le (one_div_pos.mpr hden) hgap)]
        have hn : (0:ℝ)≤m z := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hnorm hn]
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hm.trans hL) hden.le
  have hrest := (hpf s hs hne).trans hL
  have hh := norm_add_le (D s - ∑ z∈Z, (m z:ℂ)/(s-z)) (∑ z∈Z, (m z:ℂ)/(s-z))
  rw [sub_add_cancel] at hh
  have hsq := Real.sq_sqrt (show 0≤T by linarith)
  have hm : 0≤4*C*(Real.log Q+1) := by have := Real.log_nonneg hQ; positivity
  have hsT : Real.sqrt T≤T := by nlinarith only [hsq,hT,sq_nonneg (Real.sqrt T-1)]
  have he : B*Real.sqrt T*((4*C*(Real.log Q+1))*Real.sqrt T)=B*(4*C*(Real.log Q+1))*T := by
    calc _ = B*(4*C*(Real.log Q+1))*(Real.sqrt T)^2 := by ring
         _ = _ := by rw [hsq]
  rw [he] at hsum
  nlinarith only [hh,hrest,hsum,mul_le_mul_of_nonneg_left hsT hm]

/-- A linear bound on the selected horizontals contributes O(1/T). -/
theorem selected_ramp_horizontals (D : ℂ → ℂ) {a b C : ℝ} (hab : a≤b) (hb : b≤2)
    (hC : 0≤C) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) (hp : ∀ n, 0<T n)
    (bound : ∀ n (s : ℂ), |s.im|=T n → a≤s.re → s.re≤b → ‖D s‖ ≤ C*T n)
    {x ε : ℝ} (hx : 1≤x) (hε : |ε|=1) :
    Tendsto (fun n => ∫ u in a..b, rampIntegrand D u x (ε*T n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun n => (x*C*|b-a|)/(T n))
  · apply Eventually.of_forall
    intro n
    have hh (u : ℝ) (hu : u∈uIoc a b) : ‖rampIntegrand D u x (ε*T n)‖ ≤ (x*C)/(T n) := by
      rw [Set.uIoc_of_le hab] at hu
      let s : ℂ := (u:ℂ)+((ε*T n:ℝ):ℂ)*I
      have hre : s.re=u := by simp [s]
      have him : |s.im|=T n := by simp [s,abs_mul,hε,abs_of_pos (hp n)]
      have hnum : ‖(x:ℂ)^(s-1)‖≤x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),sub_re,one_re,hre]
        simpa using Real.rpow_le_rpow_of_exponent_le hx (show u-1≤1 by linarith [hu.2])
      have h1 : T n≤‖s‖ := by simpa only [him] using Complex.abs_im_le_norm s
      have h2 : T n≤‖s-1‖ := by simpa [him] using Complex.abs_im_le_norm (s-1)
      have hd := mul_le_mul h1 h2 (hp n).le (norm_nonneg _)
      have hd' := lt_of_lt_of_le (mul_pos (hp n) (hp n)) hd
      change ‖(x:ℂ)^(s-1)*(D s/(s*(s-1)))‖ ≤ _
      rw [norm_mul,norm_div,norm_mul,← mul_div_assoc,div_le_div_iff₀ hd' (hp n)]
      have hnum' := mul_le_mul hnum (bound n s him (by rw [hre]; exact hu.1.le) (by rw [hre]; exact hu.2)) (norm_nonneg _) (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right hnum' (hp n).le,
        mul_le_mul_of_nonneg_left hd (show 0≤x*C by positivity)]
    simpa only [div_mul_eq_mul_div] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  · simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=x*C*|b-a|)).mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hT)

end Zeta23.Step4Compression.Analytic.Perron

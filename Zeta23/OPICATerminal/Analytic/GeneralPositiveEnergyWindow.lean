import Zeta23.OPICATerminal.Analytic.PositiveEnergyWindow

/-! Positive-energy localization on real power windows, including the linear endpoint. -/

noncomputable section

open Filter MeasureTheory Set

namespace Zeta23.OPICATerminal

/-- The density of the positive `p`-moment with respect to Lebesgue measure.
The factor `1 / x` implements logarithmic measure on the positive half-line. -/
def generalPositiveDensity (f : ℝ → ℝ) (p x : ℝ) : ℝ :=
  (max (f x) 0 / Real.sqrt x) ^ p / x

/-- The positive `p`-moment on the complete power window. -/
def generalPositiveWindowEnergy (f : ℝ → ℝ) (p L Y : ℝ) : ℝ :=
  ∫ x in Y..Y^L, generalPositiveDensity f p x

theorem general_positive_density_eq_rpow (f : ℝ → ℝ) (p : ℝ) {x : ℝ}
    (hx : 0 < x) :
    generalPositiveDensity f p x = (max (f x) 0) ^ p * x ^ (-p / 2 - 1) := by
  unfold generalPositiveDensity
  rw [Real.sqrt_eq_rpow, Real.div_rpow (le_max_right _ _) (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hx.le, div_div, ← Real.rpow_add_one hx.ne',
    div_eq_mul_inv, ← Real.rpow_neg hx.le]
  rw [show -(1 / 2 * p + 1) = -p / 2 - 1 by ring]

theorem general_positive_density_nonneg (f : ℝ → ℝ) (p : ℝ) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ generalPositiveDensity f p x :=
  div_nonneg (Real.rpow_nonneg (div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)) _) hx

private theorem power_continuousOn {a b : ℝ} (ha : 0 < a) (r : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ r) (Icc a b) :=
  fun x hx => (Real.continuousAt_rpow_const x r (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt

theorem general_positive_density_continuousOn {f : ℝ → ℝ} {a b p : ℝ}
    (ha : 0 < a) (hcont : ContinuousOn f (Icc a b)) (hp : 0 ≤ p) :
    ContinuousOn (generalPositiveDensity f p) (Icc a b) := by
  have hmoment : ContinuousOn (fun x => (max (f x) 0)^p) (Icc a b) :=
    (hcont.sup continuousOn_const).rpow_const (fun _ _ => Or.inr hp)
  exact (hmoment.mul (power_continuousOn ha _)).congr
    (fun x hx => general_positive_density_eq_rpow f p (ha.trans_le hx.1))

private theorem self_le_power {Y r : ℝ} (hY : 1 ≤ Y) (hr : 1 ≤ r) : Y ≤ Y ^ r := by
  conv_lhs => rw [← Real.rpow_one Y]
  exact Real.rpow_le_rpow_of_exponent_le hY hr

theorem general_positive_window_energy_nonneg {f : ℝ → ℝ} {p L Y : ℝ}
    (hY : 2 ≤ Y) (hL : 1 ≤ L) : 0 ≤ generalPositiveWindowEnergy f p L Y := by
  have hY1 : 1 ≤ Y := by linarith
  apply intervalIntegral.integral_nonneg (self_le_power hY1 hL)
  intro x hx
  exact general_positive_density_nonneg f p (by linarith [hx.1])

theorem generalPositiveWindowEnergy_quadratic (f : ℝ → ℝ) {Y : ℝ}
    (hY : 0 < Y) :
    generalPositiveWindowEnergy f 2 (3/2) Y = positiveWindowEnergy f Y := by
  unfold generalPositiveWindowEnergy positiveWindowEnergy
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : 0 < x := (lt_min hY (Real.rpow_pos_of_pos hY _)).trans_le hx.1
  change generalPositiveDensity f 2 x = (max (f x) 0)^2 / x^2
  unfold generalPositiveDensity
  rw [Real.rpow_two, div_pow, Real.sq_sqrt hx'.le, div_div, pow_two x]

private theorem positive_weighted_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hcont : ContinuousOn f (Icc a b)) (θ : ℝ) :
    ContinuousOn (fun x => max (f x) 0 * x ^ (-θ-1)) (Icc a b) :=
  (hcont.sup continuousOn_const).mul (power_continuousOn ha _)

private theorem tail_integral_le {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    (∫ x in Icc a b, x ^ (-t - 1)) ≤ a ^ (-t) / t := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun hx => ha.not_ge hx.1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨by linarith, h0⟩), show -t-1+1 = -t by ring]
  calc
    _ = (a ^ (-t) - b ^ (-t)) / t := by
      field_simp [ht.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (ha.le.trans hab) _)) ht.le

private theorem moment_window_subset {f : ℝ → ℝ} {Y p c L : ℝ} (hY : 2 ≤ Y) (hp : 0 ≤ p)
    (hc : 1 ≤ c) (hcL : c ≤ L) (hcont : ContinuousOn f (Icc Y (Y^L))) :
    (∫ x in Icc (Y^c) (Y^L), generalPositiveDensity f p x) ≤
      generalPositiveWindowEnergy f p L Y := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have h₁ := self_le_power hY1 hc
  have h₂ := Real.rpow_le_rpow_of_exponent_le hY1 hcL
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₂,
    generalPositiveWindowEnergy]
  apply intervalIntegral.integral_mono_interval h₁ h₂ le_rfl _
    ((general_positive_density_continuousOn hY0 hcont hp).intervalIntegrable_of_Icc (h₁.trans h₂))
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun x hx => general_positive_density_nonneg f p (hY0.le.trans hx.1.le))

/-- The (p=1) endpoint uses monotonicity of the positive tail weight. -/
theorem general_positive_energy_window_one {f : ℝ → ℝ} {Y c L θ : ℝ}
    (hY : 2 ≤ Y) (hc : 1 ≤ c) (hcL : c ≤ L) (hθ : 1/2 < θ)
    (hcont : ContinuousOn f (Icc Y (Y^L))) :
    (∫ x in Icc (Y^c) (Y^L), max (f x) 0 * x ^ (-θ-1)) ≤
      generalPositiveWindowEnergy f 1 L Y * (Y^c) ^ (-(θ-1/2)) := by
  have hY1 : 1 ≤ Y := by linarith
  have h₁ := self_le_power hY1 hc
  have ha : 0 < Y^c := (by linarith : 0 < Y).trans_le h₁
  have hsub : ContinuousOn f (Icc (Y^c) (Y^L)) :=
    hcont.mono (fun _ hx => ⟨h₁.trans hx.1, hx.2⟩)
  let k : ℝ := (Y^c) ^ (-(θ-1/2))
  have hk : 0 ≤ k := Real.rpow_nonneg ha.le _
  have hmono : (∫ x in Icc (Y^c) (Y^L), max (f x) 0 * x ^ (-θ-1)) ≤
      ∫ x in Icc (Y^c) (Y^L), generalPositiveDensity f 1 x * k := by
    apply setIntegral_mono_on
      ((positive_weighted_continuousOn ha hsub θ).integrableOn_Icc)
      (((general_positive_density_continuousOn ha hsub (zero_le_one : 0 ≤ (1:ℝ))).mul
        continuousOn_const).integrableOn_Icc)
      measurableSet_Icc
    intro x hx
    have hx0 := ha.trans_le hx.1
    have hs : -θ-1 = (-(1:ℝ)/2-1) + (-(θ-1/2)) := by ring
    change max (f x) 0 * x ^ (-θ-1) ≤ generalPositiveDensity f 1 x * k
    rw [general_positive_density_eq_rpow f 1 hx0, Real.rpow_one, hs, Real.rpow_add hx0]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith))
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hx0.le _))
  rw [integral_mul_const] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_right
    (moment_window_subset hY zero_le_one hc hcL hcont) hk)

/-- Hölder on the later part of a complete positive-energy window. -/
theorem general_positive_energy_window_holder {f : ℝ → ℝ} {Y p q c L θ : ℝ}
    (hY : 2 ≤ Y) (hpq : p.HolderConjugate q) (hc : 1 ≤ c) (hcL : c ≤ L)
    (hθ : 1/2 < θ) (hcont : ContinuousOn f (Icc Y (Y^L))) :
    (∫ x in Icc (Y^c) (Y^L), max (f x) 0 * x ^ (-θ-1)) ≤
      (generalPositiveWindowEnergy f p L Y)^(1/p) * (Y^c)^(-(θ-1/2)) /
        (q*(θ-1/2))^(1/q) := by
  have hY1 : 1 ≤ Y := by linarith
  have h₁ := self_le_power hY1 hc
  have ha : 0 < Y^c := (by linarith : 0 < Y).trans_le h₁
  let J := Icc (Y^c) (Y^L)
  let A : ℝ → ℝ := fun x => max (f x) 0 * x ^ (-(1/2)-1/p)
  let B : ℝ → ℝ := fun x => x ^ (-(θ-1/2)-1/q)
  have hsub : ContinuousOn f J := hcont.mono (fun _ hx => ⟨h₁.trans hx.1, hx.2⟩)
  have hA : ContinuousOn A J := (hsub.sup continuousOn_const).mul (power_continuousOn ha _)
  have hB : ContinuousOn B J := power_continuousOn ha _
  have hAp : ∀ x ∈ J, A x ^ p = generalPositiveDensity f p x := by
    intro x hx
    have hx0 := ha.trans_le hx.1
    dsimp [A]
    rw [Real.mul_rpow (le_max_right _ _) (Real.rpow_nonneg hx0.le _),
      ← Real.rpow_mul hx0.le, general_positive_density_eq_rpow f p hx0]
    rw [show (-(1/2)-1/p)*p = -p/2-1 by field_simp [hpq.pos.ne']]
  have hBq : ∀ x ∈ J, B x ^ q = x ^ (-(q*(θ-1/2))-1) := by
    intro x hx
    dsimp [B]
    rw [← Real.rpow_mul (ha.trans_le hx.1).le]
    congr 1
    field_simp [hpq.symm.pos.ne']
  have hAB : ∀ x ∈ J, A x * B x = max (f x) 0 * x ^ (-θ-1) := by
    intro x hx
    dsimp [A, B]
    rw [mul_assoc, ← Real.rpow_add (ha.trans_le hx.1)]
    have hsum : 1/p + 1/q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    rw [show -(1/2)-1/p + (-(θ-1/2)-1/q) = -θ-1 by linarith]
  have hAn : ∀ᵐ x ∂(volume.restrict J), 0 ≤ A x :=
    (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx => mul_nonneg (le_max_right _ _)
        (Real.rpow_nonneg (ha.le.trans hx.1) _))
  have hBn : ∀ᵐ x ∂(volume.restrict J), 0 ≤ B x :=
    (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx => Real.rpow_nonneg (ha.le.trans hx.1) _)
  have hAm : MemLp A (ENNReal.ofReal p) (volume.restrict J) := by
    apply (integrable_norm_rpow_iff hA.integrableOn_Icc.1
      (by simp [hpq.pos]) ENNReal.ofReal_ne_top).1
    refine ((general_positive_density_continuousOn ha hsub hpq.nonneg).integrableOn_Icc).congr ?_
    filter_upwards [(ae_restrict_mem (μ := volume) measurableSet_Icc), hAn] with x hx hxn
    rw [Real.norm_of_nonneg hxn, ENNReal.toReal_ofReal hpq.nonneg, hAp x hx]
  have hBm : MemLp B (ENNReal.ofReal q) (volume.restrict J) := by
    apply (integrable_norm_rpow_iff hB.integrableOn_Icc.1
      (by simp [hpq.symm.pos]) ENNReal.ofReal_ne_top).1
    refine (power_continuousOn ha (-(q*(θ-1/2))-1)).integrableOn_Icc.congr ?_
    filter_upwards [(ae_restrict_mem (μ := volume) measurableSet_Icc), hBn] with x hx hxn
    rw [Real.norm_of_nonneg hxn, ENNReal.toReal_ofReal hpq.symm.nonneg, hBq x hx]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hAn hBn hAm hBm
  rw [setIntegral_congr_fun measurableSet_Icc hAB,
    setIntegral_congr_fun measurableSet_Icc hAp,
    setIntegral_congr_fun measurableSet_Icc hBq] at hh
  have ht : 0 < q*(θ-1/2) := mul_pos hpq.symm.pos (by linarith)
  have htail := tail_integral_le ha (Real.rpow_le_rpow_of_exponent_le hY1 hcL) ht
  have haInt : 0 ≤ ∫ x in J, generalPositiveDensity f p x :=
    setIntegral_nonneg measurableSet_Icc fun x hx => general_positive_density_nonneg f p (ha.le.trans hx.1)
  have hbInt : 0 ≤ ∫ x in J, x ^ (-(q*(θ-1/2))-1) :=
    setIntegral_nonneg measurableSet_Icc fun x hx => Real.rpow_nonneg (ha.le.trans hx.1) _
  refine hh.trans ((mul_le_mul
    (Real.rpow_le_rpow haInt (moment_window_subset hY hpq.nonneg hc hcL hcont)
      (one_div_nonneg.mpr hpq.nonneg))
    (Real.rpow_le_rpow hbInt htail (one_div_nonneg.mpr hpq.symm.nonneg))
    (Real.rpow_nonneg hbInt _) (Real.rpow_nonneg (general_positive_window_energy_nonneg hY (hc.trans hcL)) _)).trans_eq ?_)
  rw [Real.div_rpow (Real.rpow_nonneg ha.le _) ht.le, ← Real.rpow_mul ha.le, ← mul_div_assoc]
  rw [show -(q*(θ-1/2))*(1/q) = -(θ-1/2) by field_simp [hpq.symm.pos.ne']]


private theorem later_window_general_of_cofinal_small
    {f : ℝ → ℝ} {p L c θ h : ℝ} (hp : 1 ≤ p) (hc : 1 ≤ c)
    (hcL : c ≤ L) (hθ : 1/2 < θ) (hm : h < p*c*(θ-1/2))
    (hcont : ∀ u v : ℝ, 0 < u → ContinuousOn f (Icc u v)) :
    ∀ᶠ Y : ℝ in atTop, 2 ≤ Y → generalPositiveWindowEnergy f p L Y ≤ Y^h →
      (∫ x in Icc (Y^c) (Y^L), max (f x) 0 * x^(-θ-1)) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  let a := c*(θ-1/2) - h/p
  have ha : 0 < a := by
    dsimp [a]
    apply sub_pos.mpr
    exact (div_lt_iff₀ hp0).2 (by nlinarith)
  have hbound :
      ∃ K : ℝ, ∀ Y : ℝ, 2 ≤ Y → generalPositiveWindowEnergy f p L Y ≤ Y^h →
        (∫ x in Icc (Y^c) (Y^L), max (f x) 0 * x^(-θ-1)) ≤ K * Y^(-a) := by
    by_cases hp1 : p = 1
    · subst p
      refine ⟨1, fun Y hY hE => ?_⟩
      have hY0 : 0 < Y := by linarith
      calc
        _ ≤ generalPositiveWindowEnergy f 1 L Y * (Y^c)^(-(θ-1/2)) :=
          general_positive_energy_window_one hY hc hcL hθ (hcont Y _ hY0)
        _ ≤ Y^h * (Y^c)^(-(θ-1/2)) :=
          mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _)
        _ = 1 * Y^(-a) := by
          rw [one_mul, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
          congr 1
          dsimp [a]
          simp only [div_one]
          ring
    · let q := Real.conjExponent p
      have hpq : p.HolderConjugate q := .conjExponent (lt_of_le_of_ne hp (Ne.symm hp1))
      let D := (q*(θ-1/2))^(1/q)
      have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos hpq.symm.pos (by linarith)) _
      refine ⟨D⁻¹, fun Y hY hE => ?_⟩
      have hY0 : 0 < Y := by linarith
      have hE0 := general_positive_window_energy_nonneg (f := f) (p := p) hY (hc.trans hcL)
      calc
        _ ≤ (generalPositiveWindowEnergy f p L Y)^(1/p) * (Y^c)^(-(θ-1/2)) / D :=
          general_positive_energy_window_holder hY hpq hc hcL hθ (hcont Y _ hY0)
        _ ≤ (Y^h)^(1/p) * (Y^c)^(-(θ-1/2)) / D :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hE0 hE (one_div_nonneg.mpr hp0.le))
              (Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _)) hD.le
        _ = D⁻¹ * Y^(-a) := by
          rw [← Real.rpow_mul hY0.le, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
          rw [show h * (1/p) + c * -(θ-1/2) = -a by dsimp [a]; ring]
          ring
  obtain ⟨K, hK⟩ := hbound
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop K] with Y hYK
  intro hY hE
  have hY0 : 0 < Y := by linarith
  calc
    _ ≤ K * Y^(-a) := hK Y hY hE
    _ ≤ Y^a * Y^(-a) := mul_le_mul_of_nonneg_right hYK (Real.rpow_nonneg hY0.le _)
    _ = 1 := by rw [← Real.rpow_add hY0, add_neg_cancel, Real.rpow_zero]

/-- Cofinal small moments give the exact shifted logarithmic Landau window. -/
theorem shifted_windowHypU_of_cofinal_general_energy
    {f : ℝ → ℝ} {b p L c θ h : ℝ}
    (hcont : ∀ u v : ℝ, 0 < u → ContinuousOn f (Icc u v))
    (hp : 1 ≤ p) (hc : 1 < c) (hcL : c < L) (hθ : 1/2 < θ)
    (hm : h < p*c*(θ-1/2))
    (hbad : ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ generalPositiveWindowEnergy f p L Y ≤ Y^h) :
    Deduction.WindowHypU (fun u => Real.exp (-b*u) * f (Real.exp u))
      (θ-b) (L/c-1) := by
  intro η hη U0
  have hc0 : 0 < c := by linarith
  obtain ⟨B1, hB1⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hc0).eventually_ge_atTop (Real.exp U0))
  obtain ⟨B2, hB2⟩ := eventually_atTop.1
    (later_window_general_of_cofinal_small hp hc.le hcL.le hθ hm hcont)
  obtain ⟨Y, hY, hE⟩ := hbad (max B1 B2)
  have hY2 : 2 ≤ Y := (le_max_right _ _).trans hY
  have hY0 : 0 < Y := by linarith
  have hYB : max B1 B2 ≤ Y := (le_max_left _ _).trans hY
  let X := Y^c
  have hX : 0 < X := Real.rpow_pos_of_pos hY0 _
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) hc0.le
  have hstart : U0 ≤ Real.log X := by
    rw [← Real.exp_le_exp, Real.exp_log hX]
    exact hB1 Y ((le_max_left _ _).trans hYB)
  have hwidth : X ^ ((1+(L/c-1)):ℝ) = Y^L := by
    dsimp [X]
    rw [← Real.rpow_mul hY0.le]
    congr 1
    field_simp [hc0.ne']
    ring
  let J := Icc (Real.log X) ((1+(L/c-1)) * Real.log X)
  have himage : Real.exp '' J = Icc X (Y^L) := by
    dsimp [J]
    rw [Deduction.windowHypU_of_windowHyp_image, Real.exp_log hX, ← hwidth,
      Real.rpow_def_of_pos hX, mul_comm]
  let R : ℝ → ℝ := fun x => max (f x) 0
  have hweight :
      (fun u : ℝ => |Real.exp u| • (R (Real.exp u) * Real.exp u ^ (-θ-1))) =
        fun u : ℝ => (Real.exp (-b*u) * R (Real.exp u)) * Real.exp (-(θ-b)*u) := by
    rw [Deduction.windowHypU_of_windowHyp_fun]
    funext u
    calc
      _ = R (Real.exp u) * (Real.exp (-b*u) * Real.exp (-(θ-b)*u)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  have hd : ∀ u ∈ J, HasDerivWithinAt Real.exp (Real.exp u) J u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hinj : InjOn Real.exp J := Real.exp_injective.injOn
  have hJ : MeasurableSet J := measurableSet_Icc
  have hphysical : IntegrableOn (fun x => R x * x^(-θ-1)) (Icc X (Y^L)) :=
    (positive_weighted_continuousOn hX (hcont X _ hX) θ).integrableOn_Icc
  refine ⟨Real.log X, hstart, fun u => Real.exp (-b*u) * R (Real.exp u), ?_, ?_, ?_⟩
  · rw [← hweight]
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul hJ hd hinj
      (fun x => R x * x^(-θ-1))).1
    rwa [himage]
  · intro u _
    exact ⟨mul_nonneg (Real.exp_pos _).le (le_max_right _ _),
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le⟩
  · have he := integral_image_eq_integral_abs_deriv_smul hJ hd hinj
        (fun x => R x * x^(-θ-1))
    rw [himage, hweight] at he
    rw [← he]
    exact (hB2 Y ((le_max_right _ _).trans hYB) hY2 hE).trans
      (Real.one_le_exp (mul_nonneg hη.le (Real.log_nonneg hX1)))

end Zeta23.OPICATerminal

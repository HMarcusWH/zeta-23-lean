import Mathlib.Analysis.Meromorphic.NormalForm
import Zeta23Arithmetic.Lib.Analytic.Landau.PolarLandau
import Zeta23.OPICATerminal.Analytic.LandauTheorems.poleData

/-! The donor's punctured residue data, after shifting and filling removable points,
give the exact pole data required by the native Landau-window theorem. -/

open Complex Filter MeasureTheory Set Topology

noncomputable section

namespace Zeta23.OPICATerminal.Weighted

/-- The expansion applies to cancelled residues as well as genuine simple poles. -/
theorem local_simple_pole_expansion {F : ℂ → ℂ} {z r : ℂ}
    (hM : MeromorphicAt F z)
    (hR : Tendsto (fun w => (w - z) * F w) (𝓝[≠] z) (𝓝 r)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧
      ∀ᶠ w in 𝓝[≠] z, F w = r / (w - z) + h w := by
  classical
  let Q := Function.update (fun w => (w - z) * F w) z r
  have hQz : Q z = r := by simp [Q]
  have hn : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  have hQe : Q =ᶠ[𝓝[≠] z] fun w => (w - z) * F w := by
    filter_upwards [hn] with w hw
    exact Function.update_of_ne hw ..
  have hQM : MeromorphicAt Q z :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.mul hM).update z r
  have hQC : ContinuousAt Q z := by
    apply continuousWithinAt_compl_self.mp
    rw [ContinuousWithinAt, hQz]
    exact hR.congr' hQe.symm
  refine ⟨dslope Q z, Deduction.poleData_dslope (hQM.analyticAt hQC), ?_⟩
  filter_upwards [hQe, hn] with w hQw hw
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw
  rw [dslope_of_ne _ hw, slope_def_field, hQz, hQw]
  field_simp [hwz] <;> ring

/-- Translated locations with nonzero signed residue in the native domain. -/
def shiftedPoleSet (r : ℂ → ℂ) (b : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ r (z + (b : ℂ)) ≠ 0}

private theorem residue_zero_of_analyticAt {F : ℂ → ℂ} {z r : ℂ}
    (hA : AnalyticAt ℂ F z)
    (hr : Tendsto (fun w => (w - z) * F w) (𝓝[≠] z) (𝓝 r)) : r = 0 := by
  have hC : ContinuousAt (fun w => (w - z) * F w) z :=
    (continuousAt_id.sub continuousAt_const).mul hA.continuousAt
  have hLim : Tendsto (fun w => (w - z) * F w) (𝓝[≠] z) (𝓝 ((z - z) * F z)) :=
    hC.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hr (by simpa only [sub_self, zero_mul] using hLim)

private theorem shifted_laplace_integrand (R : ℝ → ℝ) (b : ℝ) (s : ℂ) (u : ℝ) :
    (R u : ℂ) * cexp ((1 - (s + (b : ℂ))) * u) =
      ((Real.exp ((1 - b) * u) * R u : ℝ) : ℂ) * cexp (-s * u) := by
  have hExp : (1 - (s + (b : ℂ))) * (u : ℂ) =
      (((1 - b) * u : ℝ) : ℂ) + -s * (u : ℂ) := by
    push_cast <;> ring
  have hRealExp : cexp (((1 - b) * u : ℝ) : ℂ) = (Real.exp ((1 - b) * u) : ℂ) :=
    (Complex.ofReal_exp _).symm
  rw [hExp, Complex.exp_add, hRealExp, Complex.ofReal_mul]
  ring

/-- In the initial convergence domain the normalized Laplace equation uses
an integrable function on the entire positive half-line. -/
theorem shifted_laplace_integrable {R : ℝ → ℝ} {r : ℂ → ℂ} (hP : IsPolar R r)
    {b : ℝ} (hb : 0 ≤ b) {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun u : ℝ =>
      ((Real.exp ((1 - b) * u) * R u : ℝ) : ℂ) * cexp (-s * u)) (Ioi 0) := by
  obtain ⟨hMeas, C, Φ, _, hGrowth, _⟩ := hP
  have hsb : 2 < (s + (b : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  exact (integrableOn_laplace_of_abs_le hMeas hGrowth hsb).congr
    (Eventually.of_forall (shifted_laplace_integrand R b s))

/-- A shifted logarithmic source retains the exact Laplace transform on the
initial convergence region. Analytic normal form supplies the correct values
at removable points inside the half-plane used by the native criterion. -/
theorem shifted_poleData_of_isPolar {R : ℝ → ℝ} {r : ℂ → ℂ}
    (hP : IsPolar R r) {b : ℝ} (hb : 0 ≤ b)
    (hsign : ∀ x : ℝ, b < x → r (x : ℂ) ≠ 0 →
      0 < (r (x : ℂ)).re ∧ (r (x : ℂ)).im = 0) :
    ∃ F : ℂ → ℂ, Deduction.PoleData
      (fun u => Real.exp ((1 - b) * u) * R u) F (shiftedPoleSet r b) := by
  obtain ⟨hMeas, C, Φ, hΦM, hGrowth, hLaplace, hAnalytic, hResidue⟩ := hP
  let D : Set ℂ := {s | 0 < s.re}
  let F₀ : ℂ → ℂ := fun s => Φ (s + (b : ℂ))
  let F : ℂ → ℂ := toMeromorphicNFOn F₀ D
  have hTranslation (s : ℂ) : AnalyticAt ℂ (fun w : ℂ => w + (b : ℂ)) s :=
    analyticAt_id.add analyticAt_const
  have hF₀ : MeromorphicOn F₀ D := fun s _ =>
    (hΦM (s + (b : ℂ))).comp_analyticAt (g := fun w : ℂ => w + (b : ℂ))
      (hTranslation s)
  have hF : MeromorphicNFOn F D := meromorphicNFOn_toMeromorphicNFOn F₀ D
  have hResidueF (z : ℂ) (hz : z ∈ D) :
      Tendsto (fun w => (w - z) * F w) (𝓝[≠] z) (𝓝 (r (z + (b : ℂ)))) := by
    have hzb : 0 < (z + (b : ℂ)).re := by
      have hz' : 0 < z.re := hz
      simpa using add_pos_of_pos_of_nonneg hz' hb
    have ht : Tendsto (fun w : ℂ => w + (b : ℂ)) (𝓝[≠] z) (𝓝[≠] (z + (b : ℂ))) :=
      Filter.map_add_right_nhdsNE.le
    have hr := (hResidue _ hzb).comp ht
    refine hr.congr' ?_
    filter_upwards [hF₀.toMeromorphicNFOn_eq_self_on_nhdsNE hz] with w hw
    change (w + (b : ℂ) - (z + (b : ℂ))) * Φ (w + (b : ℂ)) = (w - z) * F w
    have hSub : w + (b : ℂ) - (z + (b : ℂ)) = w - z := by ring
    simp only [hSub, show F w = F₀ w from hw, F₀]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by fun_prop : Measurable fun u : ℝ => Real.exp ((1 - b) * u)).mul hMeas
  · refine ⟨max C 0, fun u hu => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp ((1 - b) * u) * |R u|
          ≤ Real.exp u * (max C 0 * Real.exp u) := by
            apply mul_le_mul
            · exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb hu])
            · exact (hGrowth u hu).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
            · exact abs_nonneg _
            · exact Real.exp_nonneg _
      _ = max C 0 * Real.exp (2 * u) := by rw [two_mul, Real.exp_add]; ring
  · intro s hs
    have hsb : 2 < (s + (b : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith
    have hsb1 : 1 ≤ (s + (b : ℂ)).re := by linarith
    have hsbne : s + (b : ℂ) - 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at h'
      linarith
    have hΦA : AnalyticAt ℂ Φ (s + (b : ℂ)) := by
      have hA := hAnalytic (s + (b : ℂ)) hsb1
      have hLin : AnalyticAt ℂ (fun z : ℂ => z - 1) (s + (b : ℂ)) :=
        analyticAt_id.sub analyticAt_const
      refine (hA.div hLin hsbne).congr ?_
      filter_upwards [(continuousAt_id.sub continuousAt_const).eventually_ne hsbne] with z hz
      exact mul_div_cancel_left₀ (Φ z) hz
    have hF₀A : AnalyticAt ℂ F₀ s :=
      hΦA.comp (f := fun w : ℂ => w + (b : ℂ)) (hTranslation s)
    have hsD : s ∈ D := by
      change 0 < s.re
      linarith
    calc
      F s = F₀ s := by
        change toMeromorphicNFOn F₀ D s = F₀ s
        rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hF₀ hsD,
          toMeromorphicNFAt_eq_self.mpr hF₀A.meromorphicNFAt]
      _ = ∫ u in Ioi (0 : ℝ), (R u : ℂ) * cexp ((1 - (s + (b : ℂ))) * u) :=
        hLaplace _ hsb
      _ = ∫ u in Ioi (0 : ℝ), ((Real.exp ((1 - b) * u) * R u : ℝ) : ℂ) * cexp (-s * u) := by
        exact setIntegral_congr_fun measurableSet_Ioi (fun u _ => shifted_laplace_integrand R b s u)
  · exact fun _ hz => hz.1
  · intro z hz
    have hzD : z ∈ D := hz.1
    have hr : r (z + (b : ℂ)) = 0 := by
      by_contra hr
      exact hz.2 ⟨hzD, hr⟩
    obtain ⟨H, hHA, hHe⟩ := local_simple_pole_expansion (hF hzD).meromorphicAt (hResidueF z hzD)
    have hExt : F =ᶠ[𝓝[≠] z] H := by
      filter_upwards [hHe] with w hw
      simpa only [hr, zero_div, zero_add] using hw
    have hOrder := (hF hzD).meromorphicAt.meromorphicOrderAt_nonneg_iff.mpr ⟨H, hHA, hExt⟩
    exact ((hF hzD).meromorphicOrderAt_nonneg_iff_analyticAt.mp hOrder).differentiableAt.differentiableWithinAt
  · intro z hz
    filter_upwards [(hF (show z ∈ D from hz)).meromorphicAt.eventually_analyticAt] with w hA hw
    exact hw.2 (residue_zero_of_analyticAt hA (hResidueF w hw.1))
  · intro z hz
    refine ⟨r (z + (b : ℂ)), hz.2, ?_,
      local_simple_pole_expansion (hF (show z ∈ D from hz.1)).meromorphicAt (hResidueF z hz.1)⟩
    intro hzIm
    have hzReal : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hzIm.symm)
    have hEq : ((z.re + b : ℝ) : ℂ) = z + (b : ℂ) := by rw [Complex.ofReal_add, hzReal]
    have hNonzero : r ((z.re + b : ℝ) : ℂ) ≠ 0 := by rw [hEq]; exact hz.2
    simpa only [hEq] using hsign (z.re + b) (by linarith [hz.1]) hNonzero

end Zeta23.OPICATerminal.Weighted

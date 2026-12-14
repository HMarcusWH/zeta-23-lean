import Zeta23.RHReference.Perron.LiteralPerronRectangle
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRightLine

/-! The two principal parts of the centered character Perron integrand at one,
and its normalized finite rectangle integral inside a zero-free half-plane. -/
noncomputable section
open Asymptotics Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.RHReference

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable (d M : ℕ) [Fact d.Prime] [NeZero M]

/-- Numerator after removing the squared pole from the scaled integrand. -/
def primeErrorPerronNumerator (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (s-1) * ((M.totient : ℂ)⁻¹ + (s-1) * (logDerivMean d M s / s))

private theorem analyticAt_logDerivMean_of_nonzero {s : ℂ}
    (hn : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), entireL χ s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d M) s := by
  have ha {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      AnalyticAt ℂ (logDeriv (entireL χ)) s :=
    (analyticAt_entireL χ s).deriv.div (analyticAt_entireL χ s) (hn χ)
  unfold logDerivMean
  exact ((Finset.analyticAt_fun_sum _ fun ξ _ =>
    (ha (quadTwist ξ d)).sub (ha ξ)).sub analyticAt_const).div_const

private theorem analyticAt_primeErrorPow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z-1)) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hx0]
  exact analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

/-- The derivative of the regularized numerator supplies exactly the logarithm
and the arithmetic finite part that occur in the definition of `primeError`. -/
theorem primeErrorPerronNumerator_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primeErrorPerronNumerator d M x)
      ((Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1) 1 := by
  have hA := analyticAt_logDerivMean_of_nonzero d M
    (s := (1 : ℂ)) (fun χ => entireL_ne_zero χ (by simp))
  have hB := (hA.differentiableAt.div differentiableAt_id (by simp)).hasDerivAt
  have hpow : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (z-1)) (Real.log x : ℂ) 1 := by
    have hh := ((hasDerivAt_id (1:ℂ)).sub_const 1).const_cpow
      (c := (x : ℂ)) (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    simpa [← Complex.ofReal_log hx.le] using hh
  have hf := (((hasDerivAt_id (1:ℂ)).sub_const 1).mul hB).const_add ((M.totient : ℂ)⁻¹)
  convert hpow.mul hf using 1 <;> try rfl
  simp [div_eq_mul_inv]

/-- The scaled kernel has a double pole with leading coefficient 1/φ(M).
The local analytic remainder identifies the simple coefficient even if it is zero. -/
theorem primeErrorPerron_sub_double_residue_bigO {x : ℝ} (hx : 0 < x) :
    (fun s : ℂ => primeErrorPerronIntegrand d M x s - (M.totient : ℂ)⁻¹ / (s-1)^2 -
        ((Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1) / (s-1))
      =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
  have hA := analyticAt_logDerivMean_of_nonzero d M
    (s := (1 : ℂ)) (fun χ => entireL_ne_zero χ (by simp))
  have ha : AnalyticAt ℂ (primeErrorPerronNumerator d M x) 1 :=
    (analyticAt_primeErrorPow hx 1).mul (analyticAt_const.add
      ((analyticAt_id.sub analyticAt_const).mul (hA.div analyticAt_id (by simp))))
  obtain ⟨g,hg,hTaylor⟩ := exists_analytic_quadratic_remainder ha
  have hEq : (fun s : ℂ => primeErrorPerronIntegrand d M x s - (M.totient : ℂ)⁻¹ / (s-1)^2 -
        ((Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1) / (s-1))
      =ᶠ[𝓝[≠] (1 : ℂ)] g := by
    have hscaled {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
        (s-1)^2 * primeErrorPerronIntegrand d M x s = primeErrorPerronNumerator d M x s := by
      unfold primeErrorPerronIntegrand primeErrorPerronSeries primeErrorPerronNumerator perronRampTransform
      have hφ : (M.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
      field_simp [h0, sub_ne_zero.mpr h1, hφ]
      ring
    have hv : primeErrorPerronNumerator d M x 1 = (M.totient : ℂ)⁻¹ := by simp [primeErrorPerronNumerator]
    have h0 := (eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)).filter_mono
      (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    filter_upwards [hTaylor.filter_mono nhdsWithin_le_nhds, h0, eventually_mem_nhdsWithin] with s hT hs0 hs1
    have hs : s-1 ≠ 0 := sub_ne_zero.mpr (show s ≠ 1 from hs1)
    rw [hv, (primeErrorPerronNumerator_deriv d M hx).deriv, ← hscaled hs0 hs1] at hT
    have hdouble (c : ℂ) : (s-1)^2 * (c / (s-1)^2) = c := by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
    have hsingle (c : ℂ) : (s-1)^2 * (c / (s-1)) = c * (s-1) := by
      rw [mul_comm, sq, ← mul_assoc, div_mul_cancel₀ _ hs]
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    simpa only [mul_sub, hdouble, hsingle] using hT
  exact (hg.continuousAt.isBigO.mono nhdsWithin_le_nhds).congr' hEq.symm EventuallyEq.rfl

/-- A rectangle containing one and lying inside a zero-free half-plane has
normalized integral equal to both arithmetic centering terms. -/
theorem primeErrorPerron_rectangle_eq_residue {x β : ℝ} (hx : 0 < x) (hβ : 0 ≤ β)
    (hfree : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ},
      β < s.re → s ≠ 1 → χ.LFunction s ≠ 0)
    {z w : ℂ} (hleft : β < z.re) (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hOne : Rectangle z w ∈ 𝓝 (1 : ℂ)) :
    RectangleIntegral' (primeErrorPerronIntegrand d M x) z w =
      (Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1 := by
  let D := fun s : ℂ => (M.totient : ℂ)⁻¹ / (s-1)^2
  let F := primeErrorPerronIntegrand d M x
  have hD : HolomorphicOn D (Rectangle z w \ {1}) := by
    intro s hs
    have hp : DifferentiableAt ℂ (fun u : ℂ => (u-1)^2) s :=
      (differentiableAt_id.sub_const 1).pow 2
    have hc : DifferentiableAt ℂ (fun _ : ℂ => (M.totient : ℂ)⁻¹) s := differentiableAt_const _
    exact (hc.div hp (pow_ne_zero 2 (sub_ne_zero.mpr (show s ≠ 1 from hs.2)))).differentiableWithinAt
  have hF : HolomorphicOn F (Rectangle z w \ {1}) := by
    intro s hs
    have hr := hs.1.1
    rw [uIcc_of_le hre] at hr
    have hs1 : s ≠ 1 := hs.2
    have hsβ : β < s.re := hleft.trans_le hr.1
    have hs0 : s ≠ 0 := by intro he; simp [he] at hsβ; linarith
    have hn {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : entireL χ s ≠ 0 := by
      by_cases hp : χ = 1
      · subst χ
        simp only [entireL, ite_true, LFunctionTrivChar₁, Function.update_of_ne hs1]
        exact mul_ne_zero (sub_ne_zero.mpr hs1) (hfree 1 hsβ hs1)
      · simpa [entireL, hp] using hfree χ hsβ hs1
    have hsub : AnalyticAt ℂ (fun z : ℂ => z-1) s := analyticAt_id.sub analyticAt_const
    have hseries : AnalyticAt ℂ (primeErrorPerronSeries d M) s :=
      ((((analyticAt_const.div hsub (sub_ne_zero.mpr hs1)).div_const).add
        (analyticAt_logDerivMean_of_nonzero d M hn)).add analyticAt_const)
    have hK : AnalyticAt ℂ perronRampTransform s :=
      analyticAt_const.div (analyticAt_id.mul hsub) (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    exact (hseries.mul (hK.mul (analyticAt_primeErrorPow hx s))).differentiableAt.differentiableWithinAt
  have hFD : HolomorphicOn (F-D) (Rectangle z w \ {1}) := hF.sub hD
  have hR := Zeta23.Analytic.residueTheorem_finset (f := F-D) hre him
    ({1} : Finset ℂ) (fun _ => (Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1)
    (fun p hp => by simpa [show p = 1 from Finset.mem_singleton.mp hp] using hOne)
    (by simpa using hFD)
    (fun p hp => by simpa [show p = 1 from Finset.mem_singleton.mp hp, F, D, Pi.sub_def]
      using primeErrorPerron_sub_double_residue_bigO d M hx)
  have hDouble : RectangleIntegral' D z w = 0 := rectangleIntegral_doublePole_zero (M.totient : ℂ)⁻¹
    (not_mem_rectangleBorder_of_rectangle_mem_nhds hOne)
  have hSplit : RectangleIntegral' F z w =
      RectangleIntegral' (F-D) z w + RectangleIntegral' D z w := by
    conv_lhs => rw [show F = (F-D)+D by abel]
    unfold RectangleIntegral'
    rw [RectangleBorderIntegrable.add (HolomorphicOn.rectangleBorderIntegrable' hFD hOne)
      (HolomorphicOn.rectangleBorderIntegrable' hD hOne), smul_add]
  rw [hDouble, add_zero] at hSplit
  exact hSplit.trans (by simpa using hR)

end Zeta23Arithmetic.Research.Step4Compression.Continuation

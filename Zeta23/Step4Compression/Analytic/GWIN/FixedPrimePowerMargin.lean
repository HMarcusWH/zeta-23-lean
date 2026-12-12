import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimeTail

/-! A contour strictly to the right of 7/8 can already give the deterministic
24T window. Both tail constants may depend on the fixed pair of functions. -/
noncomputable section
open Real Set Filter
namespace Zeta23.Step4Compression.Analytic.GWIN

def FixedPowerTail (α : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, |R x| ≤ C * x ^ (-α)

/-- At 24T the coefficient can grow as exp T. A power strictly above 1/12
leaves room both for that growth and for arbitrary fixed tail constants. -/
theorem deterministic_linear_selector_abs_of_power_margin {R S : ℝ → ℝ} {α : ℝ}
    (hα : 1/12 < α) (hr : FixedPowerTail α R) (hs : FixedPowerTail α S) :
    ∀ᶠ T : ℝ in atTop, 24*T ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      |R (exp (24*T)) - A*S (exp (24*T))| ≤ exp (-T) := by
  obtain ⟨C,hC,hr⟩ := hr
  obtain ⟨D,_,hs⟩ := hs
  have grow : Tendsto (fun T : ℝ => exp (24*T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have margin : Tendsto (fun T : ℝ => exp ((24*α-2)*T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  filter_upwards [grow.eventually hr, grow.eventually hs,
    margin.eventually_ge_atTop (C+D), eventually_ge_atTop (24:ℝ)] with T hv hw hCD ht
  have h1 : 1 ≤ exp T := Real.one_le_exp (by linarith)
  have he : exp (24*T) ^ (-α) = exp (-24*α*T) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [he] at hv hw
  refine ⟨⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤T by linarith)]⟩, ?_⟩
  intro A hA
  calc
    _ ≤ |R (exp (24*T))| + |A*S (exp (24*T))| := abs_sub _ _
    _ ≤ C*exp (-24*α*T) + exp T*(D*exp (-24*α*T)) := by
      rw [abs_mul, abs_of_nonneg hA.1]
      exact add_le_add hv (mul_le_mul hA.2 hw (abs_nonneg _) (exp_pos _).le)
    _ ≤ (exp T * (C+D))*exp (-24*α*T) := by
      nlinarith only [mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hC.le h1) (exp_pos (-24*α*T)).le]
    _ ≤ (exp T * exp ((24*α-2)*T))*exp (-24*α*T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD (exp_pos _).le) (exp_pos _).le
    _ = exp (-T) := by rw [← exp_add, ← exp_add]; congr 1; ring

/-- A fixed vertical line at 43/48 leaves a power margin of 1/48. -/
theorem fixed_pair_window_of_43_48_line {R S : ℝ → ℝ}
    (hr : FixedPowerTail (1-43/48) R) (hs : FixedPowerTail (1-43/48) S) :
    FixedPairWindow R S := by
  filter_upwards [deterministic_linear_selector_abs_of_power_margin (by norm_num) hr hs] with T ht
  exact fun A hA => ⟨24*T, ht.1, (le_abs_self _).trans (ht.2 A hA)⟩

end Zeta23.Step4Compression.Analytic.GWIN

import Zeta23.Step4Compression.Native.S5Prefix.GreenPowers

noncomputable section
open Real Set MeasureTheory
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

/-- Finite Volterra envelope. Its proof uses only the compact simplex
integral, never integrability on the entire real line. -/
theorem causal_green_pow_bound (j : ℕ) (hj : 1 ≤ j) (s : ℝ) (hs : 0 ≤ s) :
    green j s ≤ exp (s/2)*s^(j-1)/((j-1).factorial:ℝ) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  clear hj
  induction n generalizing s with
  | zero =>
    simpa [green] using causal_green_one_le_exp hs
  | succ n ih =>
    have hc := (causal_green_nonneg_monotone (n+1) (by omega)).1
    have hn := (causal_green_nonneg_monotone (n+1) (by omega)).2.2.1
    have hF : Continuous (fun u : ℝ=>causalGreenOne (s-u)*green (n+1) u) :=
      (causal_green_one_continuous.comp (continuous_const.sub continuous_id)).mul hc
    let C : ℝ := exp (s/2)/(n.factorial:ℝ)
    have hG : Continuous (fun u : ℝ=>C*u^n) := continuous_const.mul (continuous_id.pow n)
    have hle : (∫ u in 0..s,causalGreenOne (s-u)*green (n+1) u) ≤ 
        ∫ u in 0..s,C*u^n := by
      apply intervalIntegral.integral_mono_on hs (hF.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _)
      intro u hu
      have h1 := causal_green_one_le_exp (sub_nonneg.mpr hu.2)
      have h2 := ih u hu.1
      have h2' : green (n+1) u ≤ exp (u/2)*u^n/(n.factorial:ℝ) := by simpa using h2
      calc
        _ ≤ exp ((s-u)/2)*(exp (u/2)*u^n/(n.factorial:ℝ)) :=
          mul_le_mul h1 h2' (hn u) (exp_nonneg _)
        _ = C*u^n := by
          dsimp [C]
          have he : exp ((s-u)/2) * exp (u/2) = exp (s/2) := by
            rw [← Real.exp_add, show (s-u)/2 + u/2 = s/2 by ring]
          rw [← he]
          ring
    have hi : (∫ u in 0..s,C*u^n)=exp (s/2)*s^(n+1)/((n+1).factorial:ℝ) := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      dsimp [C]
      have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
      have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp
      <;> ring
    simpa only [green,if_pos hs,Nat.add_sub_cancel] using hle.trans_eq hi

end Zeta23.Step4Compression.Native.S5

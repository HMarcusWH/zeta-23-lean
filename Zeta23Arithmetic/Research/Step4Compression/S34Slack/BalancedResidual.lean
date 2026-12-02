import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets

namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23.Step4Compression.Common Filter Set Real
noncomputable section

theorem pointwise_upper_of_balanced_residual (d : Nat.Primes) (M : ℕ) [NeZero M]
    (s C : ℝ)
    (hwin : ∀ᶠ t : ℝ in atTop, ∀ A ∈ Icc 0 (Real.exp t),
      ∃ u ∈ Icc t (t ^ 2),
        primeError (d : ℕ) M (Real.exp u) -
          A * primeError (d : ℕ) 1 (Real.exp u) ≤ Real.exp (-t)) :
    ∀ᶠ x : ℝ in atTop, balanced_residual d M s C x →
      primeError (d : ℕ) M x ≤ (C + 1) * x ^ (-1 / 2 + s) := by
  have hT : Tendsto (fun x : ℝ => (10 ^ 6 : ℝ) * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hT.eventually hwin] with x hx hbal
  obtain ⟨hs, hC, hx2, hA⟩ := hbal
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  obtain ⟨A, hA0, hA1, hAall⟩ := hA
  obtain ⟨u, hu, hsmall⟩ := hx A ⟨hA0, hA1⟩
  have hfirst := hAall u hu.1 hu.2
  have htail : Real.exp (-((10 ^ 6 : ℝ) * Real.log x)) ≤ x ^ (-1 / 2 + s) := by
    rw [Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_nonneg hx1
    nlinarith only [hl, hs, mul_nonneg hl hs.le]
  calc
    primeError (d : ℕ) M x =
        (primeError (d : ℕ) M x - primeError (d : ℕ) M (Real.exp u) +
          A * primeError (d : ℕ) 1 (Real.exp u)) +
        (primeError (d : ℕ) M (Real.exp u) -
          A * primeError (d : ℕ) 1 (Real.exp u)) := by ring
    _ ≤ C * x ^ (-1 / 2 + s) + Real.exp (-((10 ^ 6 : ℝ) * Real.log x)) :=
      add_le_add hfirst hsmall
    _ ≤ C * x ^ (-1 / 2 + s) + x ^ (-1 / 2 + s) :=
      add_le_add_left htail _
    _ = _ := by ring

end
end Zeta23Arithmetic.Research.Step4Compression.S34Slack

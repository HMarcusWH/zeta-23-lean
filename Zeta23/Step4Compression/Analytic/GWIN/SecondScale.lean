import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseReceivers

noncomputable section
open Real Filter
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23.Step4Compression.Analytic.GWIN

/-- The new Gamma selector, followed by the actual admissible-data relaxed
budget receiver. No old window proof is used in this composition. -/
theorem gamma_second_scale_rebase_receiver
    (P : Parameters) (ε σ : ℝ) (hε : 0<ε) (hσ : 0≤σ)
    (hs : ∀ᶠ x : ℝ in atTop,RelaxedAtScale P ε σ x) :
    ∀ᶠ x : ℝ in atTop,primeError P.d P.N₀ x≤
      (P.N₀.totient:ℝ)*x^(-1/2+6*ε+σ)+x^(-10^6:ℝ) :=
  relaxed_upper_of_selector exists_window_sub_mul_le_gamma P ε σ hε hσ hs

end Zeta23.Step4Compression.Analytic.GWIN

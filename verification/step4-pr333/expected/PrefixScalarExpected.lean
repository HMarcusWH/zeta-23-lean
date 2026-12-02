import Zeta23.Step4Compression.Native.S5Prefix.Targets

noncomputable section
open Zeta23.OPICATerminal
namespace Step4PR333Expected.PrefixScalar

def OptimizedConfinement : Prop :=
  ∀ (a θ : ℝ) (j : ℕ), 0 ≤ a → a ≤ 1/2 → 0 ≤ θ → θ<1 → 1 ≤ j →
    (∀ α : ℝ, 0<α → α<1 →
      a ≤ max (max 0 (1/2-2*(j:ℝ)*α)) (θ*a+α/2)) →
    a ≤ 1/(2*(1+4*(j:ℝ)*(1-θ)))

def AllOrderConfinement : Prop :=
  ∀ (θ : ℝ), 0 ≤ θ → θ<1 →
    (∀ J : ℕ, ∃ j : ℕ, max 1 J ≤ j ∧
      ∀ α : ℝ, 0<α → α<1 →
        displacement ≤ max (max 0 (1/2-2*(j:ℝ)*α))
          (θ*displacement+α/2)) → RiemannHypothesis

end Step4PR333Expected.PrefixScalar

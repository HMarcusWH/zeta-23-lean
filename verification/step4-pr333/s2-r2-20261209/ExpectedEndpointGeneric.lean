import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Literal generic endpoint expectations, authored before proof bodies. -/

noncomputable section
universe u
open Filter Complex
open scoped Topology

namespace R2S2EndpointExpected

def StrictMajorant : Prop :=
  ∀ {ι : Type u} (σ b : ι → ℝ) (θ : ℝ),
    (∀ i, 0 ≤ b i) → Summable b → (∀ i, σ i < θ) →
    Tendsto (fun x : ℝ => ∑' i, b i * x ^ (σ i - θ)) atTop (𝓝 0)

def StrictResiduePower : Prop :=
  ∀ {ι : Type u} (ρ a : ι → ℂ) {θ C ε : ℝ},
    (1 : ℝ) / 16 < θ → 0 ≤ C → 0 < ε →
    (∀ i, (ρ i).re < θ) → (Summable fun i => ‖a i‖) →
    ∀ᶠ x : ℝ in atTop,
      C * x ^ ((1 : ℝ) / 16 - 1) +
        ‖∑' i, a i * (x : ℂ) ^ (ρ i - 1)‖ ≤ ε * x ^ (θ - 1)

end R2S2EndpointExpected

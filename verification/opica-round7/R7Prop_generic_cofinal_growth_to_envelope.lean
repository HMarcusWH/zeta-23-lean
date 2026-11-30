import Zeta23.RHReference.NativeDirect.GeneralizedRateTransfer

noncomputable section
open Filter Set Matrix
open scoped BigOperators Topology
open Zeta23
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
namespace OPICAUnifiedR7.ResearchTargets

def generic_cofinal_growth_to_envelope : Prop :=
  ∀ (ι : Type) (Allowed : ι → Prop) (E : ι → ℝ → ℝ)
    (F : ℝ → ℝ) (a b r ε K C κ U t : ℝ),
    0 < r → 0 < ε → 0 ≤ K → 0 ≤ C → 0 ≤ κ → 1 ≤ U →
    ε + κ / r < t →
    (∃ d, Allowed d) →
    (∀ d, Allowed d → ∀ Y, 2 ≤ Y → 0 ≤ E d Y) →
    (∀ x, 2 ≤ x → |F x| ≤ K * x ^ (b + a)) →
    (∀ h : ℝ, 0 < h → h < r * a →
      ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ E d Y) →
    (∀ d, Allowed d → ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ E d Y ≤ C * Y ^ κ) →
    ∃ d, Allowed d ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Icc Y (Y ^ U), |F x| ≤ x ^ (b + t)

end OPICAUnifiedR7.ResearchTargets

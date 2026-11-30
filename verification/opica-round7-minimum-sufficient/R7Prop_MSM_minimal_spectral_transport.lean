import R7MSM_GenericDefinitions

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted Set Filter BigOperators OPICAMSM
namespace OPICAMSM.ResearchTargets

def minimal_spectral_transport : Prop :=
  ∀ (K L M N : Type) [Field K] [Field L] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module L N] (σ : K →+* L) (f : M →ₛₗ[σ] N) (S : Set M) (T : Set N), Function.Surjective f → Submodule.span K S = ⊤ → (∀ x ∈ S, f x ∈ T) → Submodule.span L T = ⊤

end OPICAMSM.ResearchTargets

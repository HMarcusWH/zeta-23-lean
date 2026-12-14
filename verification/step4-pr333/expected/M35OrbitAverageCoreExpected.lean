import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverageCoreDefs

/-! Independent statements for the finite unitary orbit average from M35. -/
open Module Finset Submodule
open scoped InnerProductSpace BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.M35OrbitAverageCore

def ProjectionTransport.{u,v} : Prop := ∀ {G : Type u} {W : Type v} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* End ℂ W), (∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (R : Submodule ℂ W) (g : G) (x : W), (R.map (ρ g)).starProjection (ρ g x) = ρ g (R.starProjection x)

def OrbitTransport.{u,v} : Prop := ∀ {G : Type u} {W : Type v} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* End ℂ W), (∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (R : Submodule ℂ W) (g s : G) (x : W), m35OrbitProj ρ R (g * s) (ρ g x) = ρ g (m35OrbitProj ρ R s x)

def MeanCommutes.{u,v} : Prop := ∀ {G : Type u} {W : Type v} [Group G] [Fintype G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* End ℂ W), (∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (R : Submodule ℂ W) (g : G), m35OrbitMean ρ R * ρ g = ρ g * m35OrbitMean ρ R

def MeanSymmetric.{u,v} : Prop := ∀ {G : Type u} {W : Type v} [Group G] [Fintype G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* End ℂ W) (R : Submodule ℂ W), (m35OrbitMean ρ R).IsSymmetric

def MeanEnergy.{u,v} : Prop := ∀ {G : Type u} {W : Type v} [Group G] [Fintype G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* End ℂ W) (R : Submodule ℂ W) (x : W),
    (⟪m35OrbitMean ρ R x, x⟫_ℂ).re = (∑ g : G, ‖(R.map (ρ g)).starProjection x‖ ^ 2) / (Fintype.card G : ℝ)

end Step4PR333Expected.M35OrbitAverageCore

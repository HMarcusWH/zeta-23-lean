import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35InvariantSplit
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverageCoreDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CoordinateDefs
import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! Frozen statements for the M43 transport of a finite orbit to orthonormal coordinates. -/

open LinearMap Matrix Module Submodule
open scoped BigOperators InnerProductSpace Matrix
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3

namespace Step4PR333Expected.M43OrbitMatrix

def AverageCoordinates.{u,v} : Prop :=
  ∀ {G : Type u} {W : Type v} [Group G] [Fintype G] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ}
    (basis : OrthonormalBasis (Fin n) ℂ W) (act : G →* End ℂ W)
    (range : Submodule ℂ W),
    averageProjection (fun g => m43Matrix basis (m35OrbitProj act range g)) =
      m43Matrix basis (m35OrbitMean act range)

def CovariantProjection.{u,v} : Prop :=
  ∀ {G : Type u} {W : Type v} [Group G] [Fintype G] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ}
    (basis : OrthonormalBasis (Fin n) ℂ W) (act : G →* End ℂ W),
    (∀ g x y, ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (range : Submodule ℂ W) (g : G),
    m43Matrix basis (m35OrbitProj act range g) =
      m43Matrix basis (act g) * m43Matrix basis (m35OrbitProj act range 1) *
        (m43Matrix basis (act g))ᴴ

def FixedCopyProjection.{u,v} : Prop :=
  ∀ {G : Type u} {W : Type v} [Group G] [Fintype G] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ}
    (basis : OrthonormalBasis (Fin n) ℂ W) (act : G →* End ℂ W),
    (∀ g x y, ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (range : Submodule ℂ W), M35Invariant act range →
    ∀ g : G,
    (m43Matrix basis (act g))ᴴ * m43Matrix basis range.starProjection.toLinearMap *
      m43Matrix basis (act g) = m43Matrix basis range.starProjection.toLinearMap

end Step4PR333Expected.M43OrbitMatrix

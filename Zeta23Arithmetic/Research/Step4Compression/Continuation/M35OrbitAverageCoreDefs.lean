import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Definition-only finite orbit projectors and their average from the M35 archive. -/
noncomputable section
open Module Finset Submodule
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W : Type*} [Group G] [Fintype G] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The orthogonal projection onto each translated subspace. -/
def m35OrbitProj (rho : G →* End ℂ W) (R : Submodule ℂ W) (s : G) : End ℂ W :=
  (R.map (rho s)).starProjection.toLinearMap

/-- Uniform group average; all norms here are those of W. -/
def m35OrbitMean (rho : G →* End ℂ W) (R : Submodule ℂ W) : End ℂ W :=
  ((Fintype.card G:ℂ)⁻¹) • ∑ s : G,m35OrbitProj rho R s

end Zeta23Arithmetic.Research.Step4Compression.Continuation

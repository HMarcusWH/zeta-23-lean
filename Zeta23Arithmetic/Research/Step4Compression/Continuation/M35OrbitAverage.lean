import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35ActualOrbit
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverageCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35InvariantSplit

/-! Four exact applications to the actual M35 theta-range average. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap
open scoped InnerProductSpace Matrix BigOperators
open scoped Fint
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

lemma m35_physical_mean_commutes (s : D.G) :
    D.m35PhysicalMean*D.m35PhysicalRep s=D.m35PhysicalRep s*D.m35PhysicalMean :=
  m35_orbit_mean_commutes D.m35PhysicalRep D.m35_physical_unitary D.m35PhysicalRange s

lemma m35_physical_mean_symmetric : D.m35PhysicalMean.IsSymmetric :=
  m35_orbit_mean_symmetric D.m35PhysicalRep D.m35PhysicalRange

lemma m35_physical_mean_energy (x : D.m35LiftedRows) : (⟪D.m35PhysicalMean x,x⟫_ℂ).re=
    (∑ s : D.G,‖(((D.projectedPoincare s).range).map D.m35LiftMap).starProjection x‖^2)/(Fintype.card D.G:ℝ) := by
  have h := m35_orbit_mean_energy D.m35PhysicalRep D.m35PhysicalRange x
  simp_rw [←D.m35_physical_range_covariance] at h
  exact h

/-- The actual physical eigenspace has a genuine orthogonal irreducible
splitting, not merely a decomposition by its eigenvalues. -/
lemma m35_physical_eigenspace_split (a : ℂ) :
    ∃ S : Finset (Submodule ℂ D.m35LiftedRows),
      (∀ F∈S,M35IrreducibleIn D.m35PhysicalRep F) ∧
      (∀ F∈S,∀ J∈S,F≠J → F≤Jᗮ) ∧ (⨆ F∈S,F)=D.m35PhysicalMean.eigenspace a := by
  exact m35_split_invariant D.m35PhysicalRep D.m35_physical_unitary _
    (m35_eigenspace_invariant D.m35PhysicalRep D.m35PhysicalMean D.m35_physical_mean_commutes a)
end Data

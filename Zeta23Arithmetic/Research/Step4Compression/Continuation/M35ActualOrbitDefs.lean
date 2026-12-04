import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalEnergyDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverageCoreDefs
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Actual M35 carrier and orbit operators, using the retained M47 action. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap
open scoped InnerProductSpace Matrix BigOperators
open scoped Fint
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

abbrev m35RowRep : D.G →* End ℂ D.rows := D.m47RowRep

abbrev m35PhysicalRep : D.G →* End ℂ D.m35LiftedRows := D.m47PhysicalRep

/-- The literal base range in the physical theta carrier. -/
abbrev m35PhysicalRange := ((D.projectedPoincare 1).range).map D.m35LiftMap

abbrev m35PhysicalMean : End ℂ D.m35LiftedRows := m35OrbitMean D.m35PhysicalRep D.m35PhysicalRange

end Data

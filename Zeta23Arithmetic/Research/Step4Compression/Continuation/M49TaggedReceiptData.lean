import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48StrongPrefixData

/-! Keep the actual M48 tagged prefix through the entire completion.
The attributed supply is a separate module. Candidate source only. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

-- The exact expressions of M48M25Bridge, without importing that branch.
abbrev m49PrefixV (D : Data P) (p : M48StrongPrefix D) : ℝ :=
  (p.w.basis.n:ℝ)*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)

abbrev m49PrefixDelta (D : Data P) (p : M48StrongPrefix D) : ℝ :=
  (p.w.basis.used.card:ℝ)*finrank ℂ D.Column*D.budget

structure M49TaggedReceipt (D : Data P) where
  «prefix» : M48StrongPrefix D
  completion : M49FixedCompletion D «prefix».w.basis.n «prefix».w.basis.y
    (m49PrefixV D «prefix») (m49PrefixDelta D «prefix»)

end Zeta23Arithmetic.Research.Step4Compression.Continuation

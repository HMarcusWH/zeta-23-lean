import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ShortWitnessData

/-! M48: the strong and exact old costs are paid by one actual prefix.
M47's 104 quartic defect interface is unchanged. Candidate source only. -/
noncomputable section
open Finset Module Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

variable {P : Parameters}

/-- Strong and historical receipts attached to the same tagged prefix.
The original t is retained; costs and all further arithmetic use used. -/
structure M48StrongPrefix (D : Data P) where
  t : Finset D.G
  w : M48ShortWitness D t
  c_pos : 0 < finrank ℂ D.Column
  d_pos : 0 < D.rowDim
  col_le : (finrank ℂ D.Column:ℝ) ≤ 2*D.rowDim
  n_pos : 0 < w.basis.n
  strong_cost : (w.basis.used.card:ℝ)*finrank ℂ D.Column ≤
    (80/19:ℝ)*D.rowDim*log D.b+finrank ℂ D.Column
  strong_rank : (1-104/D.b^4)*D.rowDim ≤ w.basis.n
  old_cost : (w.basis.used.card:ℝ)*finrank ℂ D.Column ≤ 5*D.rowDim*log (1+D.b^2)
  old_rank : (1-4/D.b^2)*D.rowDim ≤ w.basis.n

end Zeta23Arithmetic.Research.Step4Compression.Continuation

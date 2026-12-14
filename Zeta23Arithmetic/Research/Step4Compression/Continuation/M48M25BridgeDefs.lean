import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48StrongPrefixData

/-! Scalar abbreviations for the archived fixed-prefix quotient bridge. -/
noncomputable section
open Finset Module Parameters

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {P : Parameters}

abbrev m48PrefixV (D : Data P) (p : M48StrongPrefix D) : ℝ :=
  (p.w.basis.n:ℝ)*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)

abbrev m48PrefixDelta (D : Data P) (p : M48StrongPrefix D) : ℝ :=
  (p.w.basis.used.card:ℝ)*finrank ℂ D.Column*D.budget

end Zeta23Arithmetic.Research.Step4Compression.Continuation

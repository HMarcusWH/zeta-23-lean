import Zeta23.RHRC.OpicaComposition.Export

/-! Comparator-only trusted challenge/solution entry. The challenge is
an independently frozen statement, never a proof input to the solution.
The placeholder exists only in the challenge export. -/
open Lean Elab Command Meta
open Zeta23.RHRC.OpicaComposition

namespace OPICAUnifiedR7.Comparator

def challenge (targetName : Name) (kind : String) : CommandElabM Unit := do
  let c ← getConstInfo targetName
  liftTermElabM do
    let target ← expectedTarget targetName kind
    let value ← mkSorry target false
    addDecl <| .thmDecl {
      name := `r7_candidate, levelParams := c.levelParams,
      type := target, value := value}

def solution (targetName : Name) (kind : String) : CommandElabM Unit := do
  let c ← getConstInfo targetName
  liftTermElabM do
    let target ← expectedTarget targetName kind
    let result ← getConstInfo `OpicaAttempt.result
    unless ← isDefEq result.type target do throwError "R7 comparator statement mismatch"
    addDecl <| .thmDecl {
      name := `r7_candidate, levelParams := c.levelParams,
      type := target, value := mkConst `OpicaAttempt.result (result.levelParams.map Level.param)}

end OPICAUnifiedR7.Comparator

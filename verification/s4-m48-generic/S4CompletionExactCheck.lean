import S4CompletionExpected
import Zeta23Arithmetic.Research.Step4Compression.S4.CompletionReceipt

example : Zeta23Arithmetic.Research.Step4Compression.S4CompletionReviewExpected.S404 :=
  @Zeta23Arithmetic.Research.Step4Compression.S4.height_completion_receipt

open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S4.height_completion_receipt
  let e ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S4CompletionReviewExpected.S404
  match c with
  | .thmInfo _ => pure ()
  | _ => throwError "S4.04 candidate is not a theorem"
  match e with
  | .defnInfo _ => pure ()
  | _ => throwError "S4.04 expected statement is not a definition"
  unless c.numLevelParams == e.numLevelParams do
    throwError "S4.04 rigid universe arity mismatch"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s404RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S4.height_completion_receipt levels)
  let wanted := mkConst `Zeta23Arithmetic.Research.Step4Compression.S4CompletionReviewExpected.S404 levels
  unless ← Meta.isProp wanted do
    throwError "S4.04 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "S4.04 exact elaborated type mismatch"
  Lean.logInfo "S4_04_EXACT_TYPE_PASS"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S4.height_completion_receipt

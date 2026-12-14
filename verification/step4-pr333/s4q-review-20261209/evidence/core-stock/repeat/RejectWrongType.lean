import Lean
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ClearingArithmetic
def M55ClearingNegative.WrongTarget : Prop := False
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_clearing_product_ne_zero
  let e ← getConstInfo `M55ClearingNegative.WrongTarget
  match c with
  | .thmInfo _ => pure ()
  | _ => throwError "M27 candidate is not a theorem"
  match e with
  | .defnInfo _ => pure ()
  | _ => throwError "M27 expected statement is not a definition"
  unless c.numLevelParams == e.numLevelParams do
    throwError "M27 rigid universe arity mismatch"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "step4RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_clearing_product_ne_zero levels)
  let wanted := mkConst `M55ClearingNegative.WrongTarget levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

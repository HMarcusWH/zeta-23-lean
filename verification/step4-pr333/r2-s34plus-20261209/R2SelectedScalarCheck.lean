import Lean
import SelectedClearanceScalarExpected
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedClearanceScalar

/-! Later-authored standalone consumer of the pre-body scalar fixture.
Uses the copied baseline rigid type/binder verifier. UNEXECUTED; no closure,
repeat or alternate-kernel acceptance is asserted. Expected explicit telescope
has seven real variables and seven hypothesis binders (14 in total).
-/

open Lean Elab Command Meta
private partial def s34CompareBinders (actual wanted : Expr) : MetaM Nat := do
  let a ← Meta.whnf actual
  let w ← Meta.whnf wanted
  match a, w with
  | .forallE nm da ba bia, .forallE _ dw bw biw =>
    unless bia == biw do throwError "S34_BINDER_MISMATCH"
    unless ← Meta.isDefEq da dw do throwError "S34_BINDER_DOMAIN_MISMATCH"
    Meta.withLocalDecl nm bia da fun v => do
      let n ← s34CompareBinders (ba.instantiate1 v) (bw.instantiate1 v)
      return n + 1
  | .forallE .., _ => throwError "S34_BINDER_ARITY_MISMATCH"
  | _, .forallE .. => throwError "S34_BINDER_ARITY_MISMATCH"
  | _, _ =>
    unless ← Meta.isDefEq a w do throwError "S34_RESULT_MISMATCH"
    return 0

example : R2S34PlusScalarExpected.Gap := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap
  let e ← getConstInfo `R2S34PlusScalarExpected.Gap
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap levels)
  let wanted := mkConst `R2S34PlusScalarExpected.Gap levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap
  let e ← getConstInfo `R2S34PlusScalarExpected.Gap
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusScalarExpected.Gap levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_clearance_scalar_gap

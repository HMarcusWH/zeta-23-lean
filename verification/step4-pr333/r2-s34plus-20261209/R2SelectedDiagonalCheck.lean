import Lean
import SelectedClearanceScalarExpected
import SelectedClearanceObstructionExpected
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedClearanceObstruction
import R2SelectedDiagonalExpected
import R2SelectedCarrierExpected
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-!
Supplemental literal type/kernel consumers, rigid-universe and explicit
binder-signature checks. The BINDERS and challenge/binder_check algorithms
are copied from the unchanged baseline verification APIs:
qualify_s34_joint_budget_isolated.py, blob 4367b29a543ca49e7948509c281095afa8d23e6d;
intake_successor.py, blob 8ea706a61322051ea0aed725df20e862716cda11;
intake_gate.py, blob e738732a20f9ed531155f09082520ddc26e30fe2.

This later-authored supplemental probe is unexecuted. It is not a full closure,
dependency rebuild or alternate-kernel receipt. Compile expected-only modules
first. No new proof module is imported by either expected-only fixture.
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

example : R2S34PlusExpected.PrimePriceNonneg := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg
  let e ← getConstInfo `R2S34PlusExpected.PrimePriceNonneg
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg levels)
  let wanted := mkConst `R2S34PlusExpected.PrimePriceNonneg levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg
  let e ← getConstInfo `R2S34PlusExpected.PrimePriceNonneg
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.PrimePriceNonneg levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_nonneg

example : R2S34PlusExpected.LevelPriceNonneg := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg
  let e ← getConstInfo `R2S34PlusExpected.LevelPriceNonneg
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg levels)
  let wanted := mkConst `R2S34PlusExpected.LevelPriceNonneg levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg
  let e ← getConstInfo `R2S34PlusExpected.LevelPriceNonneg
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.LevelPriceNonneg levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_level_price_nonneg

example : R2S34PlusExpected.PrimePriceLeTotal := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total
  let e ← getConstInfo `R2S34PlusExpected.PrimePriceLeTotal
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total levels)
  let wanted := mkConst `R2S34PlusExpected.PrimePriceLeTotal levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total
  let e ← getConstInfo `R2S34PlusExpected.PrimePriceLeTotal
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.PrimePriceLeTotal levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_prime_price_le_total

example : R2S34PlusExpected.DeterminantNorm := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm
  let e ← getConstInfo `R2S34PlusExpected.DeterminantNorm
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm levels)
  let wanted := mkConst `R2S34PlusExpected.DeterminantNorm levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm
  let e ← getConstInfo `R2S34PlusExpected.DeterminantNorm
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.DeterminantNorm levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_determinant_norm

example : R2S34PlusExpected.DiagonalLocal := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix
  let e ← getConstInfo `R2S34PlusExpected.DiagonalLocal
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix levels)
  let wanted := mkConst `R2S34PlusExpected.DiagonalLocal levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix
  let e ← getConstInfo `R2S34PlusExpected.DiagonalLocal
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.DiagonalLocal levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix

example : R2S34PlusExpected.DiagonalIndex := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index
  let e ← getConstInfo `R2S34PlusExpected.DiagonalIndex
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index levels)
  let wanted := mkConst `R2S34PlusExpected.DiagonalIndex levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index
  let e ← getConstInfo `R2S34PlusExpected.DiagonalIndex
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.DiagonalIndex levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q
  let e ← getConstInfo `R2S34PlusExpected.CarrierQ
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierQ levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q_pos
  let e ← getConstInfo `R2S34PlusExpected.CarrierQPos
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q_pos levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierQPos levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q_pos {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.scale
  let e ← getConstInfo `R2S34PlusExpected.CarrierScale
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.scale levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierScale levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.scale {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.t
  let e ← getConstInfo `R2S34PlusExpected.CarrierT
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.t levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierT levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.t {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.count
  let e ← getConstInfo `R2S34PlusExpected.CarrierCount
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.count levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierCount levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.count {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.n
  let e ← getConstInfo `R2S34PlusExpected.CarrierN
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.n levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierN levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.n {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.y
  let e ← getConstInfo `R2S34PlusExpected.CarrierY
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.y levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierY levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.y {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.independent
  let e ← getConstInfo `R2S34PlusExpected.CarrierIndependent
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.independent levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierIndependent levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.independent {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.near
  let e ← getConstInfo `R2S34PlusExpected.CarrierNear
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.near levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierNear levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.near {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.member
  let e ← getConstInfo `R2S34PlusExpected.CarrierMember
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.member levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierMember levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.member {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.covolume
  let e ← getConstInfo `R2S34PlusExpected.CarrierCovolume
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.covolume levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusExpected.CarrierCovolume levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.covolume {n}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let exactValues : List (Name × Name) := [
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedIndexSupply,
      `R2S34PlusExpected.SelectedSupply),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ExceptionalMatricesOn,
      `R2S34PlusExpected.ExceptionalMatrices)]
  for (root, expected) in exactValues do
    let c ← getConstInfo root
    let e ← getConstInfo expected
    unless c.numLevelParams == e.numLevelParams do
      throwError "R2_SELECTED_DEFINITION_UNIVERSE_MISMATCH"
    let levels := (List.range c.numLevelParams).map fun i =>
      Level.param (Name.num (Name.mkSimple "r2RigidUniverse") i)
    let ac := mkConst root levels
    let ec := mkConst expected levels
    let actualType ← Meta.inferType ac
    let expectedType ← Meta.inferType ec
    let outer ← s34CompareBinders actualType expectedType
    let inner ← Meta.forallTelescopeReducing actualType fun xs _ =>
      s34CompareBinders (mkAppN ac xs) (mkAppN ec xs)
    logInfo m!"R2_SELECTED_EXACT_DEFINITION {root} outer={outer} inner={inner}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let wrongTypes : List (Name × Name × String) := [
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix,
      `R2S34PlusExpected.WrongDiagonalMissingLog, "missing_log_p"),
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index,
      `R2S34PlusExpected.WrongDiagonalDoubleLevel, "double_level_charge"),
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix,
      `R2S34PlusExpected.WrongDiagonalIdentityTwist, "identity_only_twist"),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.scale,
      `R2S34PlusExpected.WrongScaleOnlyLevel, "lost_all_prime_scale")]
  for (root, wrong, label) in wrongTypes do
    let c ← getConstInfo root
    let e ← getConstInfo wrong
    unless c.numLevelParams == e.numLevelParams do
      throwError "R2 negative control has unrelated universe mismatch: {label}"
    let levels := (List.range c.numLevelParams).map fun i =>
      Level.param (Name.num (Name.mkSimple "r2RigidNegativeUniverse") i)
    let actual ← Meta.inferType (mkConst root levels)
    if ← Meta.isDefEq actual (mkConst wrong levels) then
      throwError "R2 selected negative type accepted: {label}"
    logInfo m!"R2_SELECTED_NEGATIVE_REJECTED {label}"
  for (wrong, label) in [
      (`R2S34PlusExpected.WrongFamilyAfterLocal, "family_after_local_choices"),
      (`R2S34PlusExpected.WrongAddedDeltaSign, "added_delta_sign")] do
    let root := `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedIndexSupply
    let c ← getConstInfo root
    let e ← getConstInfo wrong
    unless c.numLevelParams == e.numLevelParams do
      throwError "R2 negative definition has unrelated universe mismatch: {label}"
    let levels := (List.range c.numLevelParams).map fun i =>
      Level.param (Name.num (Name.mkSimple "r2RigidNegativeUniverse") i)
    if ← Meta.isDefEq (mkConst root levels) (mkConst wrong levels) then
      throwError "R2 selected negative definition accepted: {label}"
    logInfo m!"R2_SELECTED_NEGATIVE_REJECTED {label}"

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

example : R2S34PlusObstructionExpected.NearHalf := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half
  let e ← getConstInfo `R2S34PlusObstructionExpected.NearHalf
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half levels)
  let wanted := mkConst `R2S34PlusObstructionExpected.NearHalf levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half
  let e ← getConstInfo `R2S34PlusObstructionExpected.NearHalf
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusObstructionExpected.NearHalf levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_half

example : R2S34PlusObstructionExpected.SelectedGap := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap
  let e ← getConstInfo `R2S34PlusObstructionExpected.SelectedGap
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap levels)
  let wanted := mkConst `R2S34PlusObstructionExpected.SelectedGap levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap
  let e ← getConstInfo `R2S34PlusObstructionExpected.SelectedGap
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusObstructionExpected.SelectedGap levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_gap

example : R2S34PlusObstructionExpected.DiagonalCannotMeetCap := @Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap
  let e ← getConstInfo `R2S34PlusObstructionExpected.DiagonalCannotMeetCap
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap levels)
  let wanted := mkConst `R2S34PlusObstructionExpected.DiagonalCannotMeetCap levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_M27_EXACT_TYPE_PASS"

run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap
  let e ← getConstInfo `R2S34PlusObstructionExpected.DiagonalCannotMeetCap
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap levels)
  let n ← s34CompareBinders actual (mkConst `R2S34PlusObstructionExpected.DiagonalCannotMeetCap levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap {n}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_served_diagonal_cannot_meet_cap

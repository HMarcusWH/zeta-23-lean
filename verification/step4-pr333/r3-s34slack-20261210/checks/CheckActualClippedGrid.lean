import Lean
import R3Expected.F002
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.ActualClippedGrid

/- Generated comparison source only; no qualification is implied. -/

namespace Step4AnalyticVerifier
open Lean
private partial def binderSignature (type : Expr) : MetaM (List BinderInfo) := do
  let type ← Meta.whnf type
  match type with
  | .forallE name domain body binder =>
    Meta.withLocalDecl name binder domain fun x => do
      return binder :: (← binderSignature (body.instantiate1 x))
  | _ => return []
end Step4AnalyticVerifier

example : S34SlackR3MeshExpected.RightTransport := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_right_transport
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_right_transport
  let e ← getConstInfo `S34SlackR3MeshExpected.RightTransport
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_right_transport levels)
  let wanted := mkConst `S34SlackR3MeshExpected.RightTransport levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_right_transport"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_right_transport"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_right_transport

example : S34SlackR3MeshExpected.PowerMesh := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_power_mesh_bound
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_power_mesh_bound
  let e ← getConstInfo `S34SlackR3MeshExpected.PowerMesh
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_power_mesh_bound levels)
  let wanted := mkConst `S34SlackR3MeshExpected.PowerMesh levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_power_mesh_bound"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_power_mesh_bound"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.primeError_power_mesh_bound

example : S34SlackR3MeshExpected.WindowGridEquivalence := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.pointwise_window_good_iff_clipped_grid
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.pointwise_window_good_iff_clipped_grid
  let e ← getConstInfo `S34SlackR3MeshExpected.WindowGridEquivalence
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.pointwise_window_good_iff_clipped_grid levels)
  let wanted := mkConst `S34SlackR3MeshExpected.WindowGridEquivalence levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.pointwise_window_good_iff_clipped_grid"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.pointwise_window_good_iff_clipped_grid"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.pointwise_window_good_iff_clipped_grid

example : S34SlackR3MeshExpected.BalancedGridEquivalence := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_clipped_grid
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_clipped_grid
  let e ← getConstInfo `S34SlackR3MeshExpected.BalancedGridEquivalence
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_clipped_grid levels)
  let wanted := mkConst `S34SlackR3MeshExpected.BalancedGridEquivalence levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_clipped_grid"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_clipped_grid"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_clipped_grid

example : S34SlackR3MeshExpected.SmallGridSupplier := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_small_clipped_grid
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_small_clipped_grid
  let e ← getConstInfo `S34SlackR3MeshExpected.SmallGridSupplier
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_small_clipped_grid levels)
  let wanted := mkConst `S34SlackR3MeshExpected.SmallGridSupplier levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_small_clipped_grid"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_small_clipped_grid"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_small_clipped_grid

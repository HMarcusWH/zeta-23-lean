import Lean
import R3Expected.F001
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.SignedAggregateCompensation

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

example : R3S34SlackSignedAggregateExpected.SelectedSignedOverhead := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.selected_signed_overhead_lower
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.selected_signed_overhead_lower
  let e ← getConstInfo `R3S34SlackSignedAggregateExpected.SelectedSignedOverhead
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.selected_signed_overhead_lower levels)
  let wanted := mkConst `R3S34SlackSignedAggregateExpected.SelectedSignedOverhead levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.selected_signed_overhead_lower"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.selected_signed_overhead_lower"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.selected_signed_overhead_lower

example : R3S34SlackSignedAggregateExpected.ServedSignedPivotBound := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_budget_bound
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_budget_bound
  let e ← getConstInfo `R3S34SlackSignedAggregateExpected.ServedSignedPivotBound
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_budget_bound levels)
  let wanted := mkConst `R3S34SlackSignedAggregateExpected.ServedSignedPivotBound levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_budget_bound"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_budget_bound"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_budget_bound

example : R3S34SlackSignedAggregateExpected.ServedSignedPivotDensity := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_density_at_scale
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_density_at_scale
  let e ← getConstInfo `R3S34SlackSignedAggregateExpected.ServedSignedPivotDensity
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_density_at_scale levels)
  let wanted := mkConst `R3S34SlackSignedAggregateExpected.ServedSignedPivotDensity levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_density_at_scale"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_density_at_scale"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.served_signed_pivot_density_at_scale

example : R3S34SlackSignedAggregateExpected.EventualNoSelectedUniformSignedAggregate := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_no_selected_uniform_signed_aggregate
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_no_selected_uniform_signed_aggregate
  let e ← getConstInfo `R3S34SlackSignedAggregateExpected.EventualNoSelectedUniformSignedAggregate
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_no_selected_uniform_signed_aggregate levels)
  let wanted := mkConst `R3S34SlackSignedAggregateExpected.EventualNoSelectedUniformSignedAggregate levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_no_selected_uniform_signed_aggregate"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_no_selected_uniform_signed_aggregate"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_no_selected_uniform_signed_aggregate

import Lean
import OneSidedSecondScaleExpected
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.OneSidedSecondScale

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

example : S34SlackR3FollowupExpected.UniformLowerPower := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power
  let e ← getConstInfo `S34SlackR3FollowupExpected.UniformLowerPower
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power levels)
  let wanted := mkConst `S34SlackR3FollowupExpected.UniformLowerPower levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power

example : S34SlackR3FollowupExpected.CriticalLowerPower := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical
  let e ← getConstInfo `S34SlackR3FollowupExpected.CriticalLowerPower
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical levels)
  let wanted := mkConst `S34SlackR3FollowupExpected.CriticalLowerPower levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical

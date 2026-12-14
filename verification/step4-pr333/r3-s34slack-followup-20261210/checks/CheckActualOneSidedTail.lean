import Lean
import ActualOneSidedTailExpected
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.ActualOneSidedTail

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

example : S34SlackR3FollowupExpected.ActualLowerTailReceiver := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_lower_power
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_lower_power
  let e ← getConstInfo `S34SlackR3FollowupExpected.ActualLowerTailReceiver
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_lower_power levels)
  let wanted := mkConst `S34SlackR3FollowupExpected.ActualLowerTailReceiver levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_lower_power"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_lower_power"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_lower_power

example : S34SlackR3FollowupExpected.ActualFiveFortyEighthsReceiver := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_43_48_tail
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_43_48_tail
  let e ← getConstInfo `S34SlackR3FollowupExpected.ActualFiveFortyEighthsReceiver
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_43_48_tail levels)
  let wanted := mkConst `S34SlackR3FollowupExpected.ActualFiveFortyEighthsReceiver levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_43_48_tail"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_43_48_tail"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_of_pointwise_windows_43_48_tail

example : S34SlackR3FollowupExpected.ActualSevenEighthsEquivalence := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_pointwise_windows_of_seven_eighths
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_pointwise_windows_of_seven_eighths
  let e ← getConstInfo `S34SlackR3FollowupExpected.ActualSevenEighthsEquivalence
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_pointwise_windows_of_seven_eighths levels)
  let wanted := mkConst `S34SlackR3FollowupExpected.ActualSevenEighthsEquivalence levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_pointwise_windows_of_seven_eighths"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_pointwise_windows_of_seven_eighths"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_good_iff_pointwise_windows_of_seven_eighths

example : S34SlackR3FollowupExpected.ActualSevenEighthsPopulation := @Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_pointwise_population_of_seven_eighths
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_pointwise_population_of_seven_eighths
  let e ← getConstInfo `S34SlackR3FollowupExpected.ActualSevenEighthsPopulation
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
  let actual ← Meta.inferType (mkConst `Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_pointwise_population_of_seven_eighths levels)
  let wanted := mkConst `S34SlackR3FollowupExpected.ActualSevenEighthsPopulation levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  Lean.logInfo "STEP4_ANALYTIC_EXACT_TYPE_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_pointwise_population_of_seven_eighths"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "ANALYTIC binder signature mismatch"
  Lean.logInfo "STEP4_ANALYTIC_BINDERS_PASS Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_pointwise_population_of_seven_eighths"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Slack.balanced_supplier_iff_pointwise_population_of_seven_eighths

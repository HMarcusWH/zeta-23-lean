import Zeta23.RHRC.OpicaComposition.Elaborate
import Zeta23.RHRC.OpicaComposition.Export
import Zeta23.OPICANativeTerminal.AuditCore

/-! Audit-only R7 evaluator. The restricted plan codec/elaborator is the
historical OPICA implementation. The successor performs the full structural
closure audit instead of the historical 100,000-node type/value traversal.
Only evaluator-generated data and reviewed target constants enter commands. -/
open Lean Elab Command Meta
open Zeta23.RHRC.OpicaComposition

namespace OPICAMSM.NamedAudit

private def json (s : String) : CommandElabM Json := ofExcept (Json.parse s)
private def sortedNames (xs : List Name) : Json :=
  toJson ((xs.map Name.toString).mergeSort (· < ·))

private def checkResult (n : Name) (target : Expr) (forbidden : Array String)
    (prefixes : Array String) (writeMembers : Bool) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let some info := env.find? n | throwError "candidate missing"
  liftTermElabM do
    check (mkConst n (info.levelParams.map Level.param))
    unless ← isDefEq info.type target do throwError "candidate type differs"
  let axioms ← Lean.collectAxioms n
  for ax in axioms do
    unless OPICANativeTerminalAudit.allowedAxiom ax do
      throwError "R7 forbidden axiom {ax}"
  let members ← liftTermElabM (OPICANativeTerminalAudit.closure n)
  for member in members do
    let name := member.toString
    if member != n then
      if forbidden.contains name || prefixes.any (fun p => name.startsWith p) then
        throwError "R7 forbidden transitive dependency {member}"
      let some c := env.find? member | throwError "R7 absent dependency {member}"
      if let .axiomInfo _ := c then
        unless OPICANativeTerminalAudit.allowedAxiom member do
          throwError "R7 forbidden structural axiom {member}"
      if env.contains (Name.mkSimple "RiemannHypothesis") then
        let isRH ← liftTermElabM (Meta.withNewMCtxDepth
          (Meta.isDefEq c.type (mkConst (Name.mkSimple "RiemannHypothesis"))))
        if isRH then throwError "R7 hidden unconditional RH dependency {member}"
  if writeMembers then
    -- Fixed, evaluator-owned shard paths in the worker's fresh /out volume.
    -- Bound individual files below the historical 8 MiB file cap.
    let sorted := members.qsort (fun a b => a.toString < b.toString)
    let mut index : Nat := 0
    let mut shard : Nat := 0
    while index < sorted.size do
      let filename := "closure-" ++ toString shard ++ ".jsonl"
      let handle ← liftIO <| IO.FS.Handle.mk filename .write
      let mut bytes : Nat := 0
      while index < sorted.size ∧ bytes < 2000000 do
        let n := sorted[index]!
        let row := (Json.str n.toString).compress
        if row.utf8ByteSize > 100000 then throwError "oversized declaration name"
        liftIO <| handle.putStrLn row
        bytes := bytes + row.utf8ByteSize + 1
        index := index + 1
      liftIO <| handle.flush
      shard := shard + 1
  let some value := info.value? (allowOpaque := true) | throwError "R7 proof absent"
  let dag ← liftIO <| Zeta23.RHRC.OpicaTypeExprExport.exportType info.type
  let proof ← liftIO <| Zeta23.RHRC.OpicaTypeExprExport.exportType value
  let row := Json.mkObj [
    ("schema", .str "OPICA_R7_CANDIDATE_V1"),
    ("name", .str n.toString),
    ("type_expression", ← ofExcept (Json.parse dag)),
    ("proof_expression", ← ofExcept (Json.parse proof)),
    ("axioms", sortedNames axioms.toList),
    ("count", toJson members.size),
    ("type_refs", sortedNames info.type.getUsedConstantsAsSet.toList),
    ("value_refs", sortedNames value.getUsedConstantsAsSet.toList),
    ("structural_refs", sortedNames (OPICANativeTerminalAudit.structural info))]
  let payload := row.compress
  if payload.utf8ByteSize > 7000000 then throwError "RESOURCE_EXHAUSTED: candidate expression export"
  liftIO <| IO.println ("R7_CANDIDATE\t" ++ payload)

/-- Stock kernel checks addDecl before any result is emitted. -/
def runNamedAttempt (resultName targetName : Name) (kind plan table denied deniedPrefixes : String)
    (writeMembers : Bool) : CommandElabM Unit := do
  unless resultName == `OpicaAttempt.result ||
      (resultName.toString.startsWith "R8Provider_" && resultName.toString.endsWith ".result") do
    throwError "R8 unreviewed result namespace"
  if (← getEnv).contains resultName then throwError "R8 existing result name"
  let p ← ofExcept (parsePlan (← json plan))
  let constants ← ofExcept (parseConstants (← json table))
  let forbidden ← ofExcept (fromJson? (α := Array String) (← json denied))
  let prefixes ← ofExcept (fromJson? (α := Array String) (← json deniedPrefixes))
  let (target, proof) ← liftTermElabM do
    let t ← expectedTarget targetName kind
    let proof ← elaborateClosed constants p t
    return (t, proof)
  let targetInfo ← getConstInfo targetName
  liftTermElabM <| addDecl <| .thmDecl {
    name := resultName, levelParams := targetInfo.levelParams,
    type := target, value := proof}
  checkResult resultName target forbidden prefixes writeMembers

def runAttempt (targetName : Name) (kind plan table denied deniedPrefixes : String) (writeMembers : Bool) :
    CommandElabM Unit :=
  runNamedAttempt `OpicaAttempt.result targetName kind plan table denied deniedPrefixes writeMembers

/-- Import a freshly rebuilt attempt, check its exact type independently and
re-audit its real proof, not an alleged receipt. -/
def runConsumer (targetName : Name) (kind denied deniedPrefixes : String) :
    CommandElabM Unit := do
  let target ← liftTermElabM (expectedTarget targetName kind)
  let forbidden ← ofExcept (fromJson? (α := Array String) (← json denied))
  let prefixes ← ofExcept (fromJson? (α := Array String) (← json deniedPrefixes))
  checkResult `OpicaAttempt.result target forbidden prefixes true

/-- Rebuild downstream theorem values by replacing an exact direct proof
reference with a freshly elaborated closed provider proof. Each intermediate
is kernel type-checked and only the final rebuilt theorem is added. No
archived .olean or original provider proof is injected into the environment. -/
def runRecompose (provider : Name) (path : Array Name)
    (plan table denied deniedPrefixes : String) (writeMembers : Bool) : CommandElabM Unit := do
  unless 0 < path.size && path.size ≤ 6 do throwError "R7 recomposition path budget"
  let p ← ofExcept (parsePlan (← json plan))
  let constants ← ofExcept (parseConstants (← json table))
  let forbidden ← ofExcept (fromJson? (α := Array String) (← json denied))
  let prefixes ← ofExcept (fromJson? (α := Array String) (← json deniedPrefixes))
  let providerInfo ← getConstInfo provider
  let .thmInfo _ := providerInfo | throwError "R7 provider is not a theorem"
  let initial ← liftTermElabM (elaborateClosed constants p providerInfo.type)
  let mut prev := provider
  let mut levels := providerInfo.levelParams
  let mut proof := initial
  let mut visited : Array Name := #[provider]
  for n in path do
    if visited.contains n then throwError "R7 cyclic recomposition path"
    let info ← getConstInfo n
    let .thmInfo _ := info | throwError "R7 downstream is not a theorem"
    let some body := info.value? (allowOpaque := true) | throwError "R7 missing theorem body"
    unless body.getUsedConstantsAsSet.contains prev do
      throwError "R7 missing direct proof-body edge"
    let oldName := prev
    let oldLevels := levels
    let oldProof := proof
    proof := body.replace fun e =>
      match e with
      | .const name ls =>
        if name == oldName then some (oldProof.instantiateLevelParams oldLevels ls) else none
      | _ => none
    if proof.hasFVar || proof.hasMVar || proof.hasLooseBVars then
      throwError "R7 recomposed proof is open"
    liftTermElabM do
      check proof
      unless ← isDefEq (← inferType proof) info.type do
        throwError "R7 recomposed intermediate type differs"
    prev := n
    levels := info.levelParams
    visited := visited.push n
  let resultInfo ← getConstInfo prev
  liftTermElabM <| addDecl <| .thmDecl {
    name := `OpicaAttempt.result, levelParams := levels,
    type := resultInfo.type, value := proof}
  checkResult `OpicaAttempt.result resultInfo.type
    (forbidden ++ visited.map Name.toString) prefixes writeMembers

/-- Real large-closure replay for the resource canary; not a search result.
The supplier is deliberately retained and the result cannot be admitted as a
compression. The same complete CandidateAudit checks and worker run. -/
def runLargeCalibration : CommandElabM Unit := do
  let n := `Zeta23Arithmetic.Principal.principal_weighted_upper
  let info ← getConstInfo n
  let .thmInfo _ := info | throwError "large calibration theorem absent"
  liftTermElabM <| addDecl <| .thmDecl {
    name := `OpicaAttempt.result, levelParams := info.levelParams,
    type := info.type, value := mkConst n (info.levelParams.map Level.param)}
  checkResult `OpicaAttempt.result info.type #["sorryAx","riemannHypothesis"]
    #["Zeta23.RHReference.riemannHypothesis_", "UpperTheory.", "OPICATerminalSupplier."] true

def exportFrozenTarget (targetName : Name) (kind : String) : CommandElabM Unit := do
  exportTarget targetName kind

/-- Audit a sealed support proof after actual kernel elaboration. -/
def checkNamedExisting (resultName targetName : Name) (kind denied deniedPrefixes : String)
    (writeMembers : Bool) : CommandElabM Unit := do
  unless resultName == `OpicaAttempt.result ||
      (resultName.toString.startsWith "R8Provider_" && resultName.toString.endsWith ".result") do
    throwError "MSM unreviewed result namespace"
  let target ← liftTermElabM (expectedTarget targetName kind)
  let forbidden ← ofExcept (fromJson? (α := Array String) (← json denied))
  let prefixes ← ofExcept (fromJson? (α := Array String) (← json deniedPrefixes))
  checkResult resultName target forbidden prefixes writeMembers

end OPICAMSM.NamedAudit

import Zeta23.OPICANativeTerminal.AuditCore

/-! Verify the actual declaration closure of each proof route and emit its typed,
origin-attributed dependency graph. The compiler builds and checks proof objects before
this secondary audit inspects them. -/

open Lean Elab Command

namespace NativeThreeProofAudit

structure Root where
  name : Name
  moduleName : Name
  required : List Name := []
  direct : List Name := []
  forbidden : List Name := []
  exactRH : Bool := false
  arithmetic : Bool := false
  preserved : Bool := false

private def hasPrefix (p s : String) : Bool :=
  s == p || s.startsWith (p ++ ".")

private def forbiddenOriginal (s : String) : Bool :=
  ["Zeta23WindowArithmetic", "BuildAid", "CompanionTheory", "Development",
    "Formalism", "GroundTheory", "Lemmata", "PositivityTheory", "ReciprocityTheory",
    "Supplements", "UpperTheory", "OPICATerminalSupplier"].any (fun p => hasPrefix p s)

private def forbiddenName (s : String) : Bool :=
  OPICANativeTerminalAudit.bannedName s || forbiddenOriginal s ||
  ["Zeta23Arithmetic.New.grh", "Zeta23Arithmetic.New.zeros_on_line",
    "Zeta23Arithmetic.New.zeta_zeros_on_line",
    "Zeta23Arithmetic.UpperTheory.FinalTheorems.riemannHypothesis",
    "Zeta23.RHReference.riemannHypothesis_direct_arithmetic_windows",
    "Zeta23.RHReference.riemannHypothesis_direct_displacement"].contains s

private def allowedOrigin (root : Root) (origin : String) : Bool :=
  let source := hasPrefix "Zeta23" origin &&
    !hasPrefix "Zeta23.OPICANativeTerminal" origin &&
    (root.preserved ||
      !["Zeta23.RHReference.Perron", "Zeta23.RHReference.CompactWindowSource",
        "Zeta23.RHReference.CompactEnergyAdapter", "Zeta23.RHReference.CompactEnergyClosure",
        "Zeta23.RHReference.CompactWindowAdapter",
        "Zeta23.RHReference.CompactDisplacementAdapter"].any (fun p => hasPrefix p origin))
  let donor := root.arithmetic && OPICANativeTerminalAudit.supplierOrigin origin &&
    OPICANativeTerminalAudit.permittedOrigin origin false false false
  let standard := ["Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli", "Lake"].any
    (fun p => hasPrefix p origin)
  source || donor || standard

private def refs (xs : List Name) : Json :=
  Json.arr (xs.map Name.toString |>.toArray.qsort (· < ·) |>.map Json.str)

private def moduleOf (env : Environment) (n : Name) : CommandElabM Name := do
  let some idx := env.getModuleIdxFor? n | throwError "missing declaration origin {n}"
  let some m := env.header.moduleNames[idx.toNat]? | throwError "invalid declaration origin {n}"
  return m

private def checkStockDependency (env : Environment) (root n : Name)
    (c : ConstantInfo) : CommandElabM Unit := do
  let stock := Name.mkSimple "RiemannHypothesis"
  if n != root && env.contains stock then
    let isRH ← liftTermElabM (Meta.withNewMCtxDepth (Meta.isDefEq c.type (mkConst stock)))
    if isRH then throwError "unconditional RH dependency {root} -> {n}"

/-- Inspect every reachable type, opaque proof and recursor rule. Each rule's
unique references are emitted in the structural list, including repeated
references across rules of the same recursor. -/
def audit (root : Root) : CommandElabM Unit := do
  let axioms ← Lean.collectAxioms root.name
  for ax in axioms do
    unless OPICANativeTerminalAudit.allowedAxiom ax do
      throwError "forbidden axiom {root.name} -> {ax}"
  let dependencies ← liftTermElabM (OPICANativeTerminalAudit.closure root.name)
  let members := dependencies.foldl (fun names n => names.insert n) ({} : NameSet)
  for n in root.required do
    unless members.contains n do
      throwError "missing required proof dependency {root.name} -> {n}"
  for n in root.forbidden do
    if members.contains n then
      throwError "forbidden route dependency {root.name} -> {n}"
  let env := (← getEnv).setExporting false
  let some rootInfo := env.find? root.name | throwError "missing root {root.name}"
  let origin ← moduleOf env root.name
  unless origin == root.moduleName do
    throwError "wrong root origin {root.name}, expected {root.moduleName}, got {origin}"
  let some proof := rootInfo.value? (allowOpaque := true) |
    throwError "missing root value {root.name}"
  let proofRefs := proof.getUsedConstantsAsSet
  for n in root.direct do
    unless proofRefs.contains n do
      throwError "missing direct value dependency {root.name} -> {n}"
  if root.exactRH then
    unless rootInfo.type == mkConst (Name.mkSimple "RiemannHypothesis") do
      throwError "wrong exact stock RH type {root.name}"

  let some output ← liftIO (IO.getEnv "NATIVE_THREE_PROOF_AUDIT_DIR") |
    throwError "NATIVE_THREE_PROOF_AUDIT_DIR is required"
  let dir : System.FilePath := output
  liftIO <| IO.FS.createDirAll dir
  let pending := dir / (root.name.toString ++ ".edges.pending")
  let edgePath := dir / (root.name.toString ++ ".edges.jsonl")
  let writeEdges : CommandElabM Unit := do
    let edges ← liftIO <| IO.FS.Handle.mk pending .write
    for n in dependencies.qsort (fun a b => a.toString < b.toString) do
      if forbiddenName n.toString then
        throwError "forbidden endpoint {root.name} -> {n}"
      let some c := env.find? n | throwError "missing dependency {n}"
      if let .axiomInfo _ := c then
        unless OPICANativeTerminalAudit.allowedAxiom n do
          throwError "forbidden structural axiom {n}"
      checkStockDependency env root.name n c
      let source ← moduleOf env n
      unless allowedOrigin root source.toString do
        throwError "forbidden proof origin {root.name} -> {source}: {n}"
      let values := c.value? (allowOpaque := true) |>.map (·.getUsedConstantsAsSet.toList)
      let row := Json.mkObj [
        ("name", Json.str n.toString), ("module", Json.str source.toString),
        ("type_refs", refs c.type.getUsedConstantsAsSet.toList),
        ("value_refs", refs (values.getD [])),
        ("structural_refs", refs (OPICANativeTerminalAudit.structural c))]
      liftIO <| edges.putStrLn row.compress
    liftIO <| edges.flush
  writeEdges
  liftIO <| IO.FS.rename pending edgePath
  let typeText ← liftTermElabM (Meta.ppExpr rootInfo.type)
  let receipt := Json.mkObj [
    ("schema", Json.str "NATIVE_THREE_PROOF_AUDIT_V1"),
    ("root", Json.str root.name.toString), ("module", Json.str origin.toString),
    ("type", Json.str typeText.pretty), ("type_expr", Json.str (reprStr rootInfo.type)),
    ("axioms", refs axioms.toList), ("count", toJson dependencies.size),
    ("exact_rh", toJson root.exactRH), ("required", refs root.required),
    ("direct", refs root.direct), ("forbidden", refs root.forbidden),
    ("complete_structural_edges", Json.bool true)]
  liftIO <| IO.FS.writeFile (dir / (root.name.toString ++ ".json")) (receipt.compress ++ "\n")
  logInfo m!"NATIVE_THREE_PROOF_ROOT_PASS {root.name} {dependencies.size}"

end NativeThreeProofAudit


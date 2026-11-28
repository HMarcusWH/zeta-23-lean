import Zeta23.OPICANativeTerminal.AuditCore

/-! Complete proof dependency checks for the compact supplier and its two
consumers. This verification module is never imported by a production proof. -/
open Lean Elab Command

namespace CompactWindowAudit

private def donorModules : List String :=
  ["Zeta23.OPICATerminal.Analytic.CharFamily",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.CharFamilyLFunctionNeZeroOfOneLeRe",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.GchiConj",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.GchiGrowth",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.IteratedDerivLaplace",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LFunctionConj",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauCauchy",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauCoeff",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauDichotomy",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauFinite",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauGrowthContra",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauKernelMax",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauNearest",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauPoleAsym",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LandauPoleReLe",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.LogDerivLocal",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.MellinRamp",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.WindowHypUOfWindowHyp",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.kernelIntegral",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.landauTails",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.landauWindow",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.landauWindowIneq",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.measurableGchi",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.mellinGchiModOne",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.mellinGchiOfNeOne",
   "Zeta23.OPICATerminal.Analytic.LandauTheorems.poleData",
   "Zeta23.OPICATerminal.Analytic.LandauZeroFreeCriterion",
   "Zeta23.OPICATerminal.Common",
   "Zeta23.OPICATerminal.DisplacementGrowth",
   "Zeta23.OPICATerminal.Energy",
   "Zeta23.OPICATerminal.LiteralEnergyGrowth",
   "Zeta23.OPICATerminal.PowerDetectorSupply",
   "Zeta23.OPICATerminal.SourceNormalization"]

private def originalOrigin (s : String) : Bool :=
  ["Zeta23WindowArithmetic", "BuildAid", "CompanionTheory", "Development",
   "Formalism", "GroundTheory", "Lemmata", "PositivityTheory", "ReciprocityTheory",
   "Supplements", "UpperTheory", "OPICATerminalSupplier"].any
    (fun p => s == p || s.startsWith (p ++ "."))

private def forbiddenName (s : String) : Bool :=
  OPICANativeTerminalAudit.bannedName s || originalOrigin s ||
  ["Zeta23.RHReference.riemannHypothesis_compact_literal_ramp_candidate",
   "Zeta23.RHReference.riemannHypothesis_direct_arithmetic_windows",
   "Zeta23.RHReference.riemannHypothesis_direct_displacement"].contains s

private def permittedOrigin (origin : String) (fixture : Bool) : Bool :=
  if origin == "CompactWindowAudit.SmokeFixtures" then fixture
  else if originalOrigin origin then false
  else if origin.startsWith "Zeta23.OPICATerminal." then donorModules.contains origin
  else if origin.startsWith "Zeta23.OPICANativeTerminal." then false
  else OPICANativeTerminalAudit.permittedOrigin origin false false false

private def refs (xs : List Name) : Json :=
  Json.arr (xs.map Name.toString |>.toArray.qsort (· < ·) |>.map Json.str)

/-- Audit full type, value, opaque, constructor and recursor dependencies.
The forbidden set records a mathematical route boundary rather than imports. -/
def audit (root : Name) (required direct : List Name)
    (expectedType : Option Name := none) (forbidden : List Name := [])
    (fixture : Bool := false) : CommandElabM Unit := do
  let axs ← Lean.collectAxioms root
  for ax in axs do
    unless OPICANativeTerminalAudit.allowedAxiom ax do
      throwError "forbidden axiom {root} -> {ax}"
  let members ← liftTermElabM (OPICANativeTerminalAudit.closure root)
  for n in required do
    unless members.contains n do throwError "required dependency missing {root} -> {n}"
  for n in forbidden do
    if members.contains n then throwError "forbidden route dependency {root} -> {n}"
  let env := (← getEnv).setExporting false
  let some c := env.find? root | throwError "missing audit root {root}"
  let some value := c.value? (allowOpaque := true) | throwError "missing root value {root}"
  for n in direct do
    unless value.getUsedConstantsAsSet.contains n do
      throwError "required direct proof edge missing {root} -> {n}"
  if let some expected := expectedType then
    unless c.type == mkConst expected do throwError "wrong exact root type {root}"
  let some output ← liftIO (IO.getEnv "COMPACT_WINDOW_AUDIT_DIR") |
    throwError "COMPACT_WINDOW_AUDIT_DIR is required"
  let dir : System.FilePath := output
  liftIO <| IO.FS.createDirAll dir
  let edges ← liftIO <| IO.FS.Handle.mk (dir / (root.toString ++ ".edges.jsonl")) .write
  for n in members.qsort (fun a b => a.toString < b.toString) do
    if forbiddenName n.toString then throwError "forbidden endpoint {root} -> {n}"
    let some ci := env.find? n | throwError "missing dependency {n}"
    if let .axiomInfo _ := ci then
      unless OPICANativeTerminalAudit.allowedAxiom n do throwError "forbidden structural axiom {n}"
    if n != root && env.contains (Name.mkSimple "RiemannHypothesis") then
      let isRH ← liftTermElabM <| Meta.isDefEq ci.type (mkConst (Name.mkSimple "RiemannHypothesis"))
      if isRH then throwError "unconditional RH dependency {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing source origin {n}"
    let some origin := env.header.moduleNames[idx.toNat]? | throwError "invalid source origin {n}"
    unless permittedOrigin origin.toString fixture do throwError "forbidden origin {origin}: {n}"
    let values := (ci.value? (allowOpaque := true)).map (fun e => e.getUsedConstantsAsSet.toList)
    let row := Json.mkObj [("name", Json.str n.toString), ("module", Json.str origin.toString),
      ("type_refs", refs ci.type.getUsedConstantsAsSet.toList),
      ("value_refs", refs (values.getD [])),
      ("structural_refs", refs (OPICANativeTerminalAudit.structural ci))]
    liftIO <| edges.putStrLn row.compress
  liftIO edges.flush
  let pp ← liftTermElabM (Meta.ppExpr c.type)
  let exactRH := expectedType == some (Name.mkSimple "RiemannHypothesis")
  let result := Json.mkObj [("schema", Json.str "COMPACT_WINDOW_AUDIT_V1"),
    ("root", Json.str root.toString), ("type", Json.str pp.pretty),
    ("type_expr", Json.str (reprStr c.type)), ("exact_rh", Json.bool exactRH),
    ("axioms", refs axs.toList), ("required", refs required), ("direct", refs direct),
    ("forbidden", refs forbidden), ("count", toJson members.size),
    ("fixture", Json.bool fixture), ("complete_structural_edges", Json.bool true)]
  liftIO <| IO.FS.writeFile (dir / (root.toString ++ ".json")) (result.compress ++ "\n")
  logInfo m!"COMPACT_WINDOW_ROOT_PASS {root} {members.size}"

end CompactWindowAudit

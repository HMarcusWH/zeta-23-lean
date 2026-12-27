import Zeta23.OPICANativeTerminal.AuditCore
import Zeta23.OPICATerminal.DisplacementCore
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational

/-! Verification code only. Walk private proof values, types, constructors
and recursor rules using the repository's existing closure traversal. -/

open Lean Elab Command

namespace NativeTensorAudit

private def zeroDisplacement : Prop := Zeta23.OPICATerminal.displacement = 0

def shared : List Name := [
  `Zeta23.NativeTensor.prepare,
  `Zeta23.NativeTensor.incompatible,
  `Zeta23.OPICATerminal.exists_right_zero_of_lt_displacement,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.selects,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.chebotarev,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound]

private def prohibited (n : Name) : Bool :=
  let s := n.toString
  OPICANativeTerminalAudit.bannedName s ||
    ["Zeta23.S5Transfer.", "S5Transfer.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic."].any
      (fun p => s.startsWith p) ||
    [".tensor_rh", ".tensor_critical_line", ".primeTarget", ".eventual_no_excess",
     ".CriticalLine.riemannHypothesis", ".displacement_eq_zero", ".displacement_zero_iff_stock_rh",
     ".suppliers_of_zero_displacement", ".RH_implies_on_line"].any (fun p => s.endsWith p)

/-- Compare proposition types as well as names, so renaming a terminal is insufficient. -/
private def isTerminalType (type : Expr) : CommandElabM Bool := do
  for t in [``RiemannHypothesis, ``OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine,
      ``zeroDisplacement] do
    let bad ← liftTermElabM (Meta.withNewMCtxDepth (Meta.isDefEq type (mkConst t)))
    if bad then return true
  return false

-- These aliases exercise the type guard without assuming any target.
private def namedStock : Prop := RiemannHypothesis
private def namedLine : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine
private def namedZero : Prop := Zeta23.OPICATerminal.displacement = 0

run_cmd do
  for t in [``namedStock, ``namedLine, ``namedZero] do
    unless ← isTerminalType (mkConst t) do throwError "accepted alias {t}"
  if ← isTerminalType (mkConst ``True) then throwError "terminal check rejected True"
  unless prohibited `Zeta23.Step4Compression.Common.displacement_zero_iff_stock_rh do
    throwError "accepted reverse transfer"

def audit (root origin : Name) (required : List Name) (terminal : Bool := false) :
    CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let some info := env.find? root | throwError "missing root {root}"
  let .thmInfo _ := info | throwError "not a theorem {root}"
  if terminal && info.type != mkConst ``RiemannHypothesis then
    throwError "wrong endpoint type {root}"
  let axs ← Lean.collectAxioms root
  for ax in axs do
    unless OPICANativeTerminalAudit.allowedAxiom ax do throwError "extra axiom {ax}"
  let deps ← liftTermElabM (OPICANativeTerminalAudit.closure root)
  let names := deps.foldl (fun s n => s.insert n) ({} : NameSet)
  for n in shared ++ required do
    unless names.contains n do throwError "missing dependency {root} -> {n}"
  unless terminal do
    for n in [``RiemannHypothesis, ``OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine,
        `Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair] do
      if names.contains n then throwError "supplier goes through {n}"
  let some folder ← liftIO (IO.getEnv "NATIVE_AUDIT_DIR") | throwError "missing output directory"
  let dir : System.FilePath := folder
  let stream ← liftIO <| IO.FS.Handle.mk (dir / (root.toString ++ ".jsonl")) .write
  for n in deps do
    if prohibited n then throwError "prohibited declaration {root} -> {n}"
    let some c := env.find? n | throwError "missing declaration {n}"
    if let .axiomInfo _ := c then
      unless OPICANativeTerminalAudit.allowedAxiom n do throwError "structural axiom {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing origin {n}"
    let some originName := env.header.moduleNames[idx.toNat]? | throwError "invalid origin {n}"
    if n == root && originName != origin then throwError "wrong module {originName} for {n}"
    let source := originName.toString
    if source.startsWith "Zeta23." || source.startsWith "OAI." || source.startsWith "NativeTensor." then
      if n != root || !terminal then
        if ← isTerminalType c.type then throwError "intermediate terminal via {n}"
    else
      unless ["Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "Cli", "Lake",
          "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph"].any
          (fun p => source == p || source.startsWith (p ++ ".")) do
        throwError "unexpected module {originName} for {n}"
    liftIO <| stream.putStrLn (Json.arr #[Json.str source, Json.str n.toString]).compress
  liftIO stream.flush
  liftIO <| IO.println s!"AUDITED {root} {deps.size}"

end NativeTensorAudit

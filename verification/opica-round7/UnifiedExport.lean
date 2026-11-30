import Lean
import Lean.Meta
import Lean.PrivateName
import Lean.Util.FoldConsts
import Zeta23.RHRC.OpicaTypeExprExport

/-! Audit-only successor; not imported into mathematical proofs.
The driver imports a deterministic group of modules, passes the exact
requested module inventory and exports actual compiler Name identities.
No root is reconstructed by parsing a printed declaration name. -/
open Lean Elab Command
namespace OPICAUnifiedR7

private def kind : ConstantInfo → String
  | .axiomInfo _ => "AXIOM"
  | .defnInfo _ => "DEFINITION"
  | .thmInfo _ => "THEOREM"
  | .opaqueInfo _ => "OPAQUE"
  | .quotInfo _ => "QUOTIENT"
  | .inductInfo _ => "INDUCTIVE"
  | .ctorInfo _ => "CONSTRUCTOR"
  | .recInfo _ => "RECURSOR"

private def names (xs : List Name) : Json :=
  .arr ((xs.map Name.toString).toArray.qsort (· < ·) |>.map Json.str)

private def structural (c : ConstantInfo) : List Name :=
  match c with
  | .inductInfo i => i.ctors ++ i.all
  | .ctorInfo i => [i.induct]
  | .recInfo i => i.all ++ i.rules.flatMap
      (fun r => r.ctor :: r.rhs.getUsedConstantsAsSet.toList)
  | _ => []

private def origin (env : Environment) (n : Name) : Option String := do
  let idx ← env.getModuleIdxFor? n
  let m ← env.header.moduleNames[idx.toNat]?
  pure m.toString

private def binderKind : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private def pretty (e : Expr) : MetaM String := do
  return (← Lean.PrettyPrinter.ppExpr e).pretty (width := 1000000)

private partial def outerType (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE n d b bi => .forallE n d (outerType b) bi
  | body => body

private def needsValue : ConstantInfo → Bool
  | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => true
  | _ => false

private def emitType (n : Name) (c : ConstantInfo) (m : String) : CommandElabM Unit := do
  try
    let raw ← liftIO <| Zeta23.RHRC.OpicaTypeExprExport.exportType c.type
    let dag ← match Json.parse raw with
      | .ok d => pure d
      | .error err => throwError "R7 DAG JSON: {err}"
    let (binders, conclusion) ← liftTermElabM do
      Meta.forallTelescope (outerType c.type) fun xs result => do
        let mut rows := #[]
        for i in [:xs.size] do
          let d ← xs[i]!.fvarId!.getDecl
          let cl ← Meta.isClass? d.type
          rows := rows.push <| Json.mkObj [
            ("position", toJson i), ("name", .str d.userName.toString),
            ("binder_info", .str (binderKind d.binderInfo)),
            ("domain_text", .str (← pretty d.type)),
            ("domain_is_prop", .bool (← Meta.isProp d.type)),
            ("typeclass_binder", .bool (d.binderInfo == .instImplicit)),
            ("class_name", match cl with | some k => .str k.toString | none => .null)]
        return (rows, ← pretty result)
    let axs ← Lean.collectAxioms n
    let row := Json.mkObj [
      ("name", .str n.toString), ("module", .str m),
      ("type_expression", dag), ("universe_parameters", toJson (c.levelParams.map Name.toString)),
      ("outer_telescope", .arr binders), ("conclusion_text", .str conclusion),
      ("axioms", names axs.toList)]
    let payload := row.compress
    if payload.utf8ByteSize > 8388608 then throwError "R7 atlas row exceeds byte budget"
    liftIO <| IO.println ("R7_TYPE\t" ++ payload)
  catch _ =>
    liftIO <| IO.println ("R7_TYPE_FAILURE\t" ++ (Json.mkObj [
      ("name", .str n.toString), ("module", .str m),
      ("reason", .str "EXPORT_OR_RESOURCE_FAILURE")]).compress)

/-- Complete local-module census with all three channels; optional public
theorem type DAGs. Every row has its exact defining module and visibility.
Missing values or serialization failures are explicit failures of coverage. -/
def exportModules (modules : Array String) (withTypes : Bool) : CommandElabM Unit := do
  if modules.isEmpty then throwError "empty R7 module population"
  let env := (← getEnv).setExporting false
  let mut requested : Std.HashSet String := {}
  for m in modules do
    if requested.contains m then throwError "duplicate R7 module {m}"
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "requested R7 module not imported: {m}"
    requested := requested.insert m
  let mut count : Nat := 0
  for (n, c) in env.constants do
    let some m := origin env n | continue
    if requested.contains m then
      let v := c.value? (allowOpaque := true)
      let visible := !(n.isInternal || isPrivateName n)
      let row := Json.mkObj [
        ("name", .str n.toString), ("module", .str m),
        ("kind", .str (kind c)), ("public", .bool visible),
        ("value_complete", .bool (!needsValue c || v.isSome)),
        ("type_refs", names c.type.getUsedConstantsAsSet.toList),
        ("value_refs", names ((v.map (·.getUsedConstantsAsSet.toList)).getD [])),
        ("structural_refs", names (structural c))]
      liftIO <| IO.println ("R7_EDGE\t" ++ row.compress)
      count := count + 1
      if withTypes && visible && kind c == "THEOREM" then
        emitType n c m
  liftIO <| IO.println ("R7_END\t" ++ (Json.mkObj [
    ("modules", toJson modules), ("count", toJson count), ("with_types", .bool withTypes)]).compress)

/-- Complete transitive closure for a frozen root population, including standard
library declarations. The pending set is shared across all roots. -/
def exportRootClosure (requested : Array (String × String)) (calibration : Bool := false)
    (support : Array String := #[]) (extraLimit : Nat := 0) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut index : Std.HashMap (String × String) (Array Name) := {}
  let mut keys : Std.HashSet (String × String) := {}
  for (n, m) in requested do
    let key := (n, m)
    if keys.contains key then throwError "duplicate root"
    keys := keys.insert key
  for (n, _) in env.constants do
    if let some m := origin env n then
      let key := (n.toString, m)
      if keys.contains key then
        index := index.insert key ((index.getD key #[]).push n)
  let mut pending : Array Name := #[]
  let mut seen : NameSet := {}
  let mut typed : NameSet := {}
  let mut extras : Array (String × String) := #[]
  let mut preferred : NameSet := {}
  for (n, m) in requested do
    let candidates := index.getD (n, m) #[]
    unless candidates.size == 1 do throwError "missing or ambiguous root {n}"
    let root := candidates[0]!
    let some c := env.find? root | throwError "missing root {n}"
    unless kind c == "THEOREM" || (calibration && n == "And.intro" && kind c == "CONSTRUCTOR") do
      throwError "non-theorem root {n}"
    pending := pending.push root
    seen := seen.insert root
    emitType root c m
    typed := typed.insert root
    if let some v := c.value? (allowOpaque := true) then
      for child in v.getUsedConstantsAsSet.toList do
        preferred := preferred.insert child
  for (n,c) in env.constants do
    if support.contains n.toString && !typed.contains n then
      let some m := origin env n | throwError "logical support origin missing"
      emitType n c m
      extras := extras.push (n.toString,m)
      typed := typed.insert n
      unless seen.contains n do
        seen := seen.insert n
        pending := pending.push n
  unless support.all (fun s => extras.any (fun r => r.1 == s) || requested.any (fun r => r.1 == s)) do
    throwError "missing reviewed logical support"
  let candidates := preferred.toList.toArray.qsort (fun a b => a.toString < b.toString)
  let mut nativeCount := 0
  let mut arithmeticCount := 0
  for n in candidates do
    if typed.contains n || n.isInternal || isPrivateName n then continue
    let some c := env.find? n | continue
    let some m := origin env n | continue
    if kind c != "THEOREM" then continue
    let native := m.startsWith "Zeta23."
    let arithmetic := m.startsWith "Zeta23Arithmetic."
    unless (native && nativeCount < extraLimit) || (arithmetic && arithmeticCount < extraLimit) do continue
    if native then nativeCount := nativeCount + 1 else arithmeticCount := arithmeticCount + 1
    emitType n c m
    extras := extras.push (n.toString,m)
    typed := typed.insert n
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    let some c := env.find? n | throwError "missing dependency {n}"
    let some m := origin env n | throwError "missing dependency origin {n}"
    let value := c.value? (allowOpaque := true)
    if needsValue c && value.isNone then throwError "uninspectable dependency {n}"
    let types := c.type.getUsedConstantsAsSet.toList
    let values := (value.map (·.getUsedConstantsAsSet.toList)).getD []
    let structuralRefs := structural c
    let row := Json.mkObj [
      ("name", .str n.toString), ("module", .str m), ("kind", .str (kind c)),
      ("public", .bool (!(n.isInternal || isPrivateName n))),
      ("value_complete", .bool true), ("type_refs", names types),
      ("value_refs", names values), ("structural_refs", names structuralRefs)]
    liftIO <| IO.println ("R7_EDGE\t" ++ row.compress)
    for child in types ++ values ++ structuralRefs do
      unless seen.contains child do
        seen := seen.insert child
        pending := pending.push child
  liftIO <| IO.println ("R7_ROOT_END\t" ++ (Json.mkObj [
    ("roots", .arr (requested.map (fun (n, m) => .arr #[.str n, .str m]))),
    ("extra_types", toJson extras), ("count", toJson pending.size)]).compress)

/-- Expand every dependency of every declaration in the independently selected
module population. No theorem-type claim is made for external boundary rows.
A partition is complete only if its full closure and local type census pass. -/
def exportModuleClosure (modules : Array String) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut moduleSet : Std.HashSet String := {}
  for m in modules do
    if moduleSet.contains m then throwError "duplicate closure module {m}"
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "closure module not imported {m}"
    moduleSet := moduleSet.insert m
  let mut pending : Array Name := #[]
  let mut seen : NameSet := {}
  for (n, _) in env.constants do
    if let some m := origin env n then
      if moduleSet.contains m then
        pending := pending.push n
        seen := seen.insert n
  let localCount := pending.size
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    let some c := env.find? n | throwError "missing closure dependency {n}"
    let some m := origin env n | throwError "missing closure origin {n}"
    let v := c.value? (allowOpaque := true)
    let types := c.type.getUsedConstantsAsSet.toList
    let values := (v.map (·.getUsedConstantsAsSet.toList)).getD []
    let st := structural c
    let row := Json.mkObj [
      ("name", .str n.toString), ("module", .str m), ("kind", .str (kind c)),
      ("public", .bool (!(n.isInternal || isPrivateName n))),
      ("value_complete", .bool (!needsValue c || v.isSome)),
      ("type_refs", names types), ("value_refs", names values),
      ("structural_refs", names st)]
    liftIO <| IO.println ("R7_EDGE\t" ++ row.compress)
    for child in types ++ values ++ st do
      unless seen.contains child do
        seen := seen.insert child
        pending := pending.push child
  liftIO <| IO.println ("R7_CLOSURE_END\t" ++ (Json.mkObj [
    ("modules", toJson modules), ("local_count", toJson localCount),
    ("count", toJson pending.size)]).compress)

/-- Export the body of independently authored transparent Prop definitions.
Keep these records separate from the proved theorem atlas. -/
def exportPropositions (requested : Array String) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut seen : Std.HashSet String := {}
  for wanted in requested do
    if seen.contains wanted then throwError "duplicate proposition target {wanted}"
    seen := seen.insert wanted
    let mut found : Array (Name × ConstantInfo) := #[]
    for (n, c) in env.constants do
      if n.toString == wanted then
        found := found.push (n, c)
    unless found.size == 1 do throwError "missing or ambiguous proposition {wanted}"
    let (n, c) := found[0]!
    let some m := origin env n | throwError "missing proposition origin"
    unless m.startsWith "R7Prop_" do
      throwError "wrong proposition source {wanted}"
    let some e := c.value? (allowOpaque := false) |
      throwError "target proposition is not transparent"
    unless ← liftTermElabM (Meta.isProp e) do throwError "target is not a proposition"
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then throwError "open proposition target"
    let raw ← liftIO <| Zeta23.RHRC.OpicaTypeExprExport.exportType e
    let dag ← ofExcept (Json.parse raw)
    let axs ← Lean.collectAxioms n
    let row := Json.mkObj [
      ("name", .str wanted), ("module", .str m),
      ("type_expression", dag), ("type_constants", names e.getUsedConstantsAsSet.toList),
      ("axioms", names axs.toList)]
    let payload := row.compress
    if payload.utf8ByteSize > 7000000 then throwError "proposition export budget"
    liftIO <| IO.println ("R7_PROPOSITION\t" ++ payload)
  liftIO <| IO.println ("R7_PROPOSITION_END\t" ++ (toJson requested).compress)

/-- Preflight checks actual compiler name, defining module and theorem kind
without printing large dependent types or exporting a full proof closure. -/
def checkRootIdentities (requested : Array (String × String)) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut found : Std.HashMap (String × String) Nat := {}
  for (n, c) in env.constants do
    if let some m := origin env n then
      let key := (n.toString, m)
      if requested.contains key && kind c == "THEOREM" then
        found := found.insert key (found.getD key 0 + 1)
  for key in requested do
    unless found.getD key 0 == 1 do throwError "R7 missing or ambiguous target root {key.1} ({key.2})"
  liftIO <| IO.println ("R7_TARGET_ROOTS\t" ++ (toJson requested).compress)

end OPICAUnifiedR7

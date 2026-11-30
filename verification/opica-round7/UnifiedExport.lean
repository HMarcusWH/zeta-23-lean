import Lean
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
      let public := !(n.isInternal || isPrivateName n)
      let row := Json.mkObj [
        ("name", .str n.toString), ("module", .str m),
        ("kind", .str (kind c)), ("public", .bool public),
        ("value_complete", .bool (!needsValue c || v.isSome)),
        ("type_refs", names c.type.getUsedConstantsAsSet.toList),
        ("value_refs", names ((v.map (·.getUsedConstantsAsSet.toList)).getD [])),
        ("structural_refs", names (structural c))]
      liftIO <| IO.println ("R7_EDGE\t" ++ row.compress)
      count := count + 1
      if withTypes && public && kind c == "THEOREM" then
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
  liftIO <| IO.println ("R7_END\t" ++ (Json.mkObj [
    ("modules", toJson modules), ("count", toJson count), ("with_types", .bool withTypes)]).compress)

end OPICAUnifiedR7

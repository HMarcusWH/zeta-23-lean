import Zeta23.RHRC.RegisteredClaimBindings
import Lean.Elab.Command
import Lean.PrivateName
import Lean.Util.FoldConsts

open Lean
open Lean.Elab Command

namespace Zeta23.RHRC

/-
Compiler-facing dependency exporter for RHKG Phase 2B.

This is AUDIT_ONLY. It creates no theorem authority and proves no mathematics.
It reads the elaborated Lean environment and emits a deterministic line protocol
for the Python receipt builder. RH remains OPEN.
-/

private def isProjectLocalModule (s : String) : Bool :=
  s == "Zeta23" || s.startsWith "Zeta23."

private def kindString : ConstantInfo → String
  | .axiomInfo _ => "AXIOM"
  | .defnInfo _ => "DEFINITION"
  | .thmInfo _ => "THEOREM"
  | .opaqueInfo _ => "OPAQUE"
  | .quotInfo _ => "QUOTIENT"
  | .inductInfo _ => "INDUCTIVE"
  | .ctorInfo _ => "CONSTRUCTOR"
  | .recInfo _ => "RECURSOR"

private def structuralDependencies : ConstantInfo → Array Name
  | .inductInfo info => (info.ctors ++ info.all).toArray
  | .ctorInfo info => #[info.induct]
  | .recInfo info => info.all.toArray
  | _ => #[]

private def emitDeclaration (env : Environment) (modules : Array String)
    (decl : Name) : CommandElabM Bool := do
  let some info := env.find? decl
    | throwError "RHKG dependency export: unknown declaration {decl}"
  let moduleText := match env.getModuleIdxFor? decl with
    | some idx => modules[idx.toNat]!
    | none => "-"
  let privateOrInternalText := if decl.isInternal || isPrivateName decl then "1" else "0"
  liftIO <| IO.println s!"RHKG_DEP_DECL\t{decl}\t{moduleText}\t{kindString info}\t{privateOrInternalText}"
  return isProjectLocalModule moduleText

private def emitChannel
    (source : Name) (deps : NameSet) (channel : String) : CommandElabM Unit := do
  let mut line := s!"RHKG_DEP_CHANNEL\t{source}\t{channel}"
  for dep in deps do
    line := line ++ "\t" ++ dep.toString
  liftIO <| IO.println line

private partial def visit
    (env : Environment) (modules : Array String) (pending : List Name)
    (visited emitted scheduled : NameHashSet) : CommandElabM Unit := do
  match pending with
  | [] => return
  | decl :: rest =>
      if visited.contains decl then
        visit env modules rest visited emitted scheduled
      else
        let some info := env.find? decl
          | throwError "RHKG dependency export: unknown declaration {decl}"
        let mut emitted := emitted
        if !(emitted.contains decl) then
          let _ ← emitDeclaration env modules decl
          emitted := emitted.insert decl
        -- The receipt records presence-by-channel, not occurrence multiplicity.
        -- NameSet prevents repeated appearances in a large proof term from
        -- creating duplicate protocol edges or duplicate traversal work.
        let typeDeps := info.type.getUsedConstantsAsSet
        let valueDeps := match info.value? (allowOpaque := true) with
          | some value => value.getUsedConstantsAsSet
          | none => ({} : NameSet)
        let structureDeps :=
          (NameSet.ofArray (structuralDependencies info)).filter fun dep => dep != decl

        -- Preserve exact expression-level self references if Lean emits them.
        -- Structural membership self-links are excluded because they are
        -- declaration-family bookkeeping rather than constant use.
        -- Every root is scheduled up front. On first emission, resolve the
        -- owner once and immediately schedule local dependencies. Later uses
        -- (including external boundaries) never repeat the module lookup.
        let mut next := rest
        let mut scheduled := scheduled
        for deps in [typeDeps, valueDeps, structureDeps] do
          for dep in deps do
            if !(emitted.contains dep) then
              let projectLocal ← emitDeclaration env modules dep
              emitted := emitted.insert dep
              if !(scheduled.contains dep) && projectLocal then
                next := dep :: next
                scheduled := scheduled.insert dep

        -- Emit at most one protocol record per declaration/channel rather than
        -- one IO.println per edge. The Python side reconstructs the same exact
        -- channel presence relation from the batched records.
        emitChannel decl typeDeps "TYPE"
        emitChannel decl valueDeps "VALUE"
        emitChannel decl structureDeps "STRUCTURE"

        visit env modules next (visited.insert decl) emitted scheduled

/--
Emit the local Zeta23 dependency closure rooted at the supplied declarations.
External constants are emitted as boundary nodes but are not recursively expanded.
-/
public def exportDependencies (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut scheduled : NameHashSet := {}
  for root in roots do
    scheduled := scheduled.insert root
  visit env (env.allImportedModuleNames.map (·.toString)) roots.toList {} {} scheduled


/--
Load the complete source-only root inventory from a canonical UTF-8 two-column
TSV file, instead of elaborating thousands of Lean root literals inside one
run_cmd. Every line is exactFullName<TAB>definingModule followed by LF.

Resolve strings against the imported compiler environment itself: pretty-
printed Lean names cannot in general be reconstructed safely by parsing text.
Reject absent, ambiguous, wrong-kind, private or wrong-module roots.

This reader is audit-only, never a new theorem or axiom.
-/
public def exportDependenciesFile (path : String) : CommandElabM Unit := do
  let fileText ← liftIO <| IO.FS.readFile path
  let env ← getEnv
  let mut index : Std.HashMap String (Array Name) := {}
  -- Index only requested keys. The full parser below still rejects malformed
  -- rows, duplicates, wrong modules, ambiguity and private names.
  let mut requested : Std.HashSet String := {}
  for line in fileText.splitOn "\n" do
    if let [declText, moduleText] := line.splitOn "\t" then
      requested := requested.insert moduleText
      index := index.insert (declText ++ "\u001f" ++ moduleText) #[]
  let modules := env.allImportedModuleNames.map fun name =>
    let text := name.toString
    if requested.contains text && isProjectLocalModule text then some text else none
  for (decl, _) in env.constants do
    if let some idx := env.getModuleIdxFor? decl then
      if let some moduleText := modules[idx.toNat]! then
        let key := decl.toString ++ "\u001f" ++ moduleText
        if let some previous := index[key]? then
          index := index.insert key (previous.push decl)
  let mut roots : Array Name := #[]
  let mut seen : NameHashSet := {}
  let mut sawTerminalNewline := false
  for line in fileText.splitOn "\n" do
    if line.isEmpty then
      if sawTerminalNewline then
        throwError "RHKG source-only root file contains an extra empty line"
      sawTerminalNewline := true
    else
      if sawTerminalNewline then
        throwError "RHKG source-only root file contains an internal empty line"
      match line.splitOn "\t" with
      | [declText, moduleText] =>
          if declText.isEmpty || moduleText.isEmpty then
            throwError "RHKG source-only root file has empty declaration/module"
          let key := declText ++ "\u001f" ++ moduleText
          let candidateNames := index.getD key #[]
          if candidateNames.size != 1 then
            throwError "RHKG source-only root is absent or ambiguous: {declText} in {moduleText} ({candidateNames.size} compiler matches)"
          let decl := candidateNames[0]!
          if seen.contains decl then
            throwError "RHKG source-only root duplicated: {decl}"
          let some info := env.find? decl
            | throwError "RHKG source-only root absent from environment: {decl}"
          if kindString info != "THEOREM" then
            throwError "RHKG source-only root is not a theorem: {decl}"
          if decl.isInternal || isPrivateName decl then
            throwError "RHKG source-only root is private/internal: {decl}"
          roots := roots.push decl
          seen := seen.insert decl
      | _ =>
          throwError "RHKG source-only root file has invalid tab-separated row"
  if !sawTerminalNewline then
    throwError "RHKG source-only root file has no canonical final newline"
  if roots.isEmpty then
    throwError "RHKG source-only root inventory is empty"
  liftIO <| IO.eprintln s!"RHKG_ROOT_INVENTORY_LOADED\t{roots.size}"
  -- One traversal and ONE global visited/scheduled set; no output truncation.
  exportDependencies roots

end Zeta23.RHRC

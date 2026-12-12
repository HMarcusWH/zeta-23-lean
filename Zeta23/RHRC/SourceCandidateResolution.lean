import Lean.Elab.Command
import Lean.PrivateName

open Lean
open Lean.Elab Command

namespace Zeta23.RHRC

/-
Compiler-facing source-candidate resolver for the RHRC integration layer.

AUDIT_ONLY. This module does not create theorem authority. It resolves
source-discovery candidates against Lean's elaborated environment using the exact
originating module plus the source-spelled declaration-name suffix. Ambiguity and
missing matches fail closed.
RH remains OPEN.
-/

structure SourceCandidateQuery where
  sourceId : String
  moduleName : String
  shortName : String
  sourceKind : String
deriving Repr

private def moduleOf? (env : Environment) (decl : Name) : Option Name :=
  match env.getModuleIdxFor? decl with
  | none => none
  | some modIdx => some env.allImportedModuleNames[modIdx.toNat]!

private def kindString : ConstantInfo → String
  | .axiomInfo _ => "AXIOM"
  | .defnInfo _ => "DEFINITION"
  | .thmInfo _ => "THEOREM"
  | .opaqueInfo _ => "OPAQUE"
  | .quotInfo _ => "QUOTIENT"
  | .inductInfo _ => "INDUCTIVE"
  | .ctorInfo _ => "CONSTRUCTOR"
  | .recInfo _ => "RECURSOR"

private def finalComponentString? (decl : Name) : Option String :=
  decl.components.getLast?.map (·.toString)

private def candidateKey (moduleName leafName : String) : String :=
  moduleName ++ "\u001f" ++ leafName

private def sourceLeafName (sourceName : String) : String :=
  (sourceName.splitOn ".").getLast!

private def sourceNameMatches (decl : Name) (sourceName : String) : Bool :=
  let full := decl.toString
  full == sourceName || full.endsWith ("." ++ sourceName)

private def sanitizeProtocolField (s : String) : String :=
  ((s.replace "\t" " ").replace "\n" " ").replace "\r" " "

private def prettyType (type : Expr) : CommandElabM String :=
  liftTermElabM do
    let fmt ← Lean.PrettyPrinter.ppExpr type
    return sanitizeProtocolField s!"{fmt}"

private def sourceKindCompatible (sourceKind compilerKind : String) : Bool :=
  match sourceKind with
  | "THEOREM" | "LEMMA" => compilerKind == "THEOREM"
  | "DEF" | "DEFINITION" | "ABBREV" | "INSTANCE" => compilerKind == "DEFINITION"
  | "STRUCTURE" => compilerKind == "INDUCTIVE"
  | "OPAQUE" => compilerKind == "OPAQUE"
  | "AXIOM" => compilerKind == "AXIOM"
  | "INDUCTIVE" => compilerKind == "INDUCTIVE"
  | _ => false

/--
Resolve source-discovery candidates against the exact compiler environment.

Protocol:
RHRC_CANDIDATE_RESULT <source-id> <status> <match-count>
  <full-name-or-dash> <module-or-dash> <compiler-kind-or-dash>
  <private/internal 0|1|-> <pretty-type-or-dash> <ambiguous-names-or-dash>

The output is a discovery/audit receipt only.
-/
public def resolveSourceCandidates (queries : Array SourceCandidateQuery) : CommandElabM Unit := do
  let env ← getEnv
  let mut index : Std.HashMap String (Array Name) := {}

  -- Restrict the index to requested modules and leaves, retaining every
  -- compiler match in enumeration order for exact ambiguity diagnostics.
  let mut requested : Std.HashSet String := {}
  for query in queries do
    requested := requested.insert query.moduleName
    index := index.insert (candidateKey query.moduleName (sourceLeafName query.shortName)) #[]
  let modules := env.allImportedModuleNames.map fun name =>
    let text := name.toString
    if requested.contains text then some text else none
  for (decl, _) in env.constants do
    if let some idx := env.getModuleIdxFor? decl then
      if let some moduleText := modules[idx.toNat]! then
        if let some shortName := finalComponentString? decl then
          let key := candidateKey moduleText shortName
          if let some prior := index[key]? then
            index := index.insert key (prior.push decl)

  for query in queries do
    let leafName := sourceLeafName query.shortName
    let candidateMatches :=
      (index.getD (candidateKey query.moduleName leafName) #[]).filter
        (fun decl => sourceNameMatches decl query.shortName)
    if candidateMatches.isEmpty then
      liftIO <| IO.println s!"RHRC_CANDIDATE_RESULT\t{query.sourceId}\tNO_COMPILER_MATCH\t0\t-\t-\t-\t-\t-\t-"
    else if candidateMatches.size > 1 then
      let names := String.intercalate "," <| candidateMatches.toList.map (·.toString)
      liftIO <| IO.println s!"RHRC_CANDIDATE_RESULT\t{query.sourceId}\tAMBIGUOUS_COMPILER_MATCH\t{candidateMatches.size}\t-\t{query.moduleName}\t-\t-\t-\t{names}"
    else
      let decl := candidateMatches[0]!
      let some info := env.find? decl
        | throwError "candidate resolver: environment index lost declaration {decl}"
      let moduleText :=
        match moduleOf? env decl with
        | some moduleName => moduleName.toString
        | none => "-"
      let compilerKind := kindString info
      let privateOrInternal := decl.isInternal || isPrivateName decl
      let status :=
        if !sourceKindCompatible query.sourceKind compilerKind then
          "KIND_MISMATCH"
        else if privateOrInternal then
          "RESOLVED_PRIVATE_OR_INTERNAL"
        else
          "RESOLVED_UNIQUE"
      let typeText ← prettyType info.type
      let privateText := if privateOrInternal then "1" else "0"
      liftIO <| IO.println s!"RHRC_CANDIDATE_RESULT\t{query.sourceId}\t{status}\t1\t{decl}\t{moduleText}\t{compilerKind}\t{privateText}\t{typeText}\t-"

private def parseSourceCandidateLine (line : String) : Except String SourceCandidateQuery :=
  match line.splitOn "\t" with
  | [sourceId, moduleName, shortName, sourceKind] =>
      .ok { sourceId, moduleName, shortName, sourceKind }
  | fields =>
      .error s!"expected 4 tab-separated fields, got {fields.length}"

/--
Read candidate queries from a UTF-8 TSV file and resolve them in one imported
Lean environment. The file protocol avoids embedding thousands of candidate
records into one Lean syntax tree.
-/
public def resolveSourceCandidatesFile (path : String) : CommandElabM Unit := do
  let text ← liftIO <| IO.FS.readFile path
  let mut queries : Array SourceCandidateQuery := #[]
  for line in text.splitOn "\n" do
    unless line.isEmpty do
      match parseSourceCandidateLine line with
      | .ok query => queries := queries.push query
      | .error message =>
          throwError "candidate resolver query file {path}: {message}: {line}"
  resolveSourceCandidates queries

end Zeta23.RHRC

"""M24–M26 additive intake / exact-type replay helpers. Not proof authority."""
import collections
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
PREFIX = "verification/step4-pr333/"
CONT = "Zeta23Arithmetic/Research/Step4Compression/Continuation/"
OLD_ATTR = CONT + "M22AttributedGeneratorRefactor.lean"
NEW_SCOPES = frozenset({"continuation-intake-core", "continuation-intake-attributed",
                        "continuation-intake-population"})
SCOPE_COUNTS = {"continuation-intake-core": 46, "continuation-intake-attributed": 10,
                "continuation-intake-population": 3}
TRANCHE_COUNTS = {24: 22, 25: 15, 26: 22}
PROVENANCE_COUNTS = {"PREVIOUS_PROPOSED_STATEMENT": 45,
                     "SOURCE_HEADER_TRANSCRIPTION_NOT_INDEPENDENT": 14}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def imports(source):
    # Restricted to this intake's simple single-module import lines. Reject
    # rather than silently miss a novel import syntax in new source.
    result = set()
    for line in source.splitlines():
        if re.match(r"^\s*import\b", line):
            m = re.fullmatch(r"\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)\s*", line)
            require(m is not None, "unsupported intake import syntax: " + line)
            result.add(m.group(1).replace(".", "/") + ".lean")
    return result


def challenge(root, expected):
    """Strict provisional definitional equality, with rigid universe parameters.

    This is in addition to the actual Lean `example : expected := @root`
    kernel check. It is conservative about universe ordering; a mismatch is
    an explicit failure, never an invitation to weaken the statement.
    """
    require(IDENT.fullmatch(root) and IDENT.fullmatch(expected), "invalid constant identity")
    return f'''open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `{root}
  let e ← getConstInfo `{expected}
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
  let actual ← Meta.inferType (mkConst `{root} levels)
  let wanted := mkConst `{expected} levels
  unless ← Meta.isProp wanted do
    throwError "M27 expected definition is not a proposition"
  unless ← Meta.isDefEq actual wanted do
    throwError "M27 exact elaborated type mismatch"
  liftIO <| IO.println "STEP4_M27_EXACT_TYPE_PASS"
'''


def permitted(path, scope, record):
    """Do not expose new proof modules to an old replay or attributed modules
    to a non-attributed replay. This is module isolation, not a closure audit.
    """
    attributed = set(record["attributed_modules"])
    if path in attributed:
        if scope == "continuation-intake-attributed":
            return True
        return scope == "continuation-attributed" and path == OLD_ATTR
    new = set(record["candidate_modules"]) | set(record["definition_modules"])
    if path not in new:
        return True
    if scope == "continuation-intake-population":
        return path == CONT + "M26Population.lean"
    return scope in {"continuation-intake-core", "continuation-intake-attributed"}


def validate_new_intake(record, paths, helpers, expected, git, source):
    """Check exact staged population against immutable blobs and root registry.

    `git` is the enclosing exact-checkout git function. `source` reads current
    checkout bytes. No external artifact or mutable proof status is accepted.
    """
    require(record["schema"] == "STEP4_PR333_M24_M26_INTAKE_V1" and
            record["proof_authority"] is False and record["supplier_promotions"] == 0 and
            record["original_contract_units"] == 186, "intake authority")
    require(record["candidate_bodies"] == 59 and record["expected_challenges"] == 59,
            "intake count")
    selected = [r for r in helpers if r.get("replay_scope") in NEW_SCOPES]
    require(len(selected) == len({r["root"] for r in selected}) == 59, "new roots")
    require(collections.Counter(r["replay_scope"] for r in selected) == SCOPE_COUNTS,
            "replay scope denominator")
    require(collections.Counter(r["tranche"] for r in selected) == TRANCHE_COUNTS,
            "tranche denominator")
    require(collections.Counter(r["expected_provenance"] for r in selected) == PROVENANCE_COUNTS,
            "expected statement provenance")
    require(sorted(selected, key=lambda x: x["root"]) == sorted(record["roots"], key=lambda x: x["root"]),
            "root mapping differs from intake")
    modules = {r["file"] for r in selected}
    attr = {r["file"] for r in selected if r["source_class"] == "attributed"} | {OLD_ATTR}
    require(len(modules) == 17 and set(record["candidate_modules"]) == modules, "proof module inventory")
    require(set(record["attributed_modules"]) == attr and len(attr) == 5, "attributed module inventory")
    defs = set(record["definition_modules"])
    require(defs == {CONT+"M25CompletionDefinitions.lean", CONT+"M26RebaseDefinitions.lean"},
            "definition-only inventory")
    expected_paths = {PREFIX+"expected/"+r["expected"].split(".")[1]+"Expected.lean" for r in selected}
    require(len(expected_paths) == 9 and expected_paths == set(record["expected_modules"]), "expected inventory")
    freeze = record["expected_source_commit"]
    for p in expected_paths | defs:
        require(git("rev-parse", freeze+":"+p) == record["file_blobs"][p], "frozen statement/definition blob: "+p)
    for r in selected:
        require(r["proof_authority"] is False and r["covers"] == [] and
                r["status"] == "HELPER_CANDIDATE_UNCOMPILED" and r["epoch"] == "compact", "root authority")
        require(IDENT.fullmatch(r["root"]) and IDENT.fullmatch(r["expected"]), "constant identity")
        require((r["replay_scope"] == "continuation-intake-attributed") == (r["source_class"] == "attributed"),
                "attributed scope mismatch")
        require(permitted(r["file"], r["replay_scope"], record), "root outside replay scope")
        require(expected[r["expected"].split(".")[1]+"Expected"] == freeze, "expected freeze")
        p = PREFIX+"expected/"+r["expected"].split(".")[1]+"Expected.lean"
        require(re.search(r"^def " + re.escape(r["expected"].split(".")[-1]) + r"\s*:", source(p), re.M),
                "missing expected declaration")
    control_paths={PREFIX+f"m{n}_{kind}" for n in (24,25,26) for kind in ("controls.py","receipt.json")}
    require(set(record["file_blobs"]) == modules|defs|expected_paths|control_paths,
            "payload blob denominator")
    for p,b in record["file_blobs"].items():
        require(p in paths and git("rev-parse", "HEAD:"+p) == b, "intake source blob: "+p)
    for p in modules|defs|expected_paths:
        for dep in imports(source(p)):
            require(p in attr or dep not in attr, "attributed import: "+p+" -> "+dep)
            require(p not in defs|expected_paths or dep not in modules, "statement imports candidate: "+dep)
    return {"intake_roots":59,"new_proof_modules":17,"definition_modules":2,
            "statement_files":9,"transcribed_type_challenges":14,
            "attributed_roots":10,"population_roots":3,"proof_authority":False}

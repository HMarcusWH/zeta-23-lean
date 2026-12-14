"""Strict root reports, binder challenges, and closed native proof dependencies."""
from collections import Counter
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from intake_successor import challenge, MARKER
from closure_successor import CHANNELS, outputs
from m36_policy import parse_axiom_report
from scope import require

BINDERS = r'''
open Lean Elab Command Meta
private partial def nativeCompareBinders (actual wanted : Expr) : MetaM Nat := do
  let a ← Meta.whnf actual
  let w ← Meta.whnf wanted
  match a, w with
  | .forallE nm da ba bia, .forallE _ dw bw biw =>
    unless bia == biw do throwError "NATIVE_BINDER_MISMATCH"
    unless ← Meta.isDefEq da dw do throwError "NATIVE_BINDER_DOMAIN_MISMATCH"
    Meta.withLocalDecl nm bia da fun v => do
      let n ← nativeCompareBinders (ba.instantiate1 v) (bw.instantiate1 v)
      return n + 1
  | .forallE .., _ => throwError "NATIVE_BINDER_ARITY_MISMATCH"
  | _, .forallE .. => throwError "NATIVE_BINDER_ARITY_MISMATCH"
  | _, _ =>
    unless ← Meta.isDefEq a w do throwError "NATIVE_RESULT_MISMATCH"
    return 0
'''


def rigid(root, expected):
    return challenge(root, expected) + f'''
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `{root}
  let e ← getConstInfo `{expected}
  unless c.numLevelParams == e.numLevelParams do throwError "NATIVE_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "nativeRigidUniverse") i)
  let actual ← Meta.inferType (mkConst `{root} levels)
  let n ← nativeCompareBinders actual (mkConst `{expected} levels)
  logInfo m!"NATIVE_BINDER_PASS {root} {{n}}"
'''


def positive_reports(text, rows):
    roots = [r["root"] for r in rows]
    require(text.count(MARKER) == len(roots), "exact-type report denominator differs")
    matches = re.findall(r"NATIVE_BINDER_PASS (\S+) (\d+)(?:\r?\n|$)", text)
    require(Counter(r for r, _ in matches) == Counter(roots), "missing/duplicate/incorrect binder reports")
    axioms = {root: parse_axiom_report(root, text) for root in roots}
    require(all(v is not None for v in axioms.values()), "missing/repeated/forbidden axiom report")
    return {"roots": roots, "binder_counts": {r: int(n) for r, n in matches}, "axioms": axioms}


def negative_result(code, text, diagnostic):
    require(code == 1 and text.count(diagnostic) == 1 and "NATIVE_BINDER_PASS" not in text and
            not any(s in text for s in ("unknown module prefix", "does not exist", "invalid object file")),
            "negative control failed before or outside its intended comparator")


def alternate_reports(text, rows):
    matches = re.findall(r"^NATIVE_ALTERNATE_PASS (\S+) ([1-9][0-9]*)$", text, re.M)
    roots = [r["root"] for r in rows]
    require(Counter(r for r, _ in matches) == Counter(roots), "alternate root denominator differs")
    require(len(re.findall(r"^NATIVE_VALID_EXPORT_PASS [1-9][0-9]*$", text, re.M)) == 1,
            "alternate positive export control missing")
    require(text.count("NATIVE_INVALID_EXPORT_REJECTED") == 1,
            "alternate invalid export rejection missing or duplicated")
    return {root: int(count) for root, count in matches}


def audit_graph(graph, rows):
    pairs = sorted((r["root"], r["file"].removesuffix(".lean").replace("/", ".")) for r in rows)
    # This applies the existing complete four-channel closure and rejects every
    # arithmetic-project origin. Step4Closure additionally checks each native
    # theorem's compiled type against unconditional Mathlib RH while exporting.
    result = outputs(Path(graph), pairs, native_source_joins=True)
    nodes = {}
    with Path(graph).open() as stream:
        for line in stream:
            row = json.loads(line)
            if "schema" in row:
                break
            nodes[row["name"]] = row
    for root, _ in pairs:
        seen, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            row = nodes[name]
            require(not row["module"].startswith("Zeta23Arithmetic"), "arithmetic dependency " + name)
            require(not name.startswith(("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")),
                    "forbidden native dependency " + name)
            for channel in CHANNELS:
                pending.extend(set(row[channel]) - seen)
    result["unconditional_rh_check"] = "ENFORCED_BY_COMPILED_EXTRACTOR"
    result["forbidden_origins"] = ["Zeta23Arithmetic"]
    return result


def negative_probes():
    base = '''import Lean
namespace NativeControl
def Expected.{u} : Prop := ∀ (α : Type u) (x : α), True
theorem positive.{u} : ∀ (α : Type u) (x : α), True := fun _ _ => True.intro
theorem extra.{u} : True → ∀ (α : Type u) (x : α), True := fun _ _ _ => True.intro
theorem implicit.{u} : ∀ {α : Type u} (x : α), True := fun _ => True.intro
def Wrong.{u} : Prop := ∀ (α : Type u) (x : α), False
def NaturalExponent : Prop := ∀ ε : Nat, 0 < ε → True
theorem realExponent : ∀ ε : Int, 0 < ε → True := fun _ _ => True.intro
end NativeControl
'''
    cases = [
        ("positive", "NativeControl.positive", "NativeControl.Expected", None),
        ("extra-premise", "NativeControl.extra", "NativeControl.Expected", "M27 exact elaborated type mismatch"),
        ("implicit-binder", "NativeControl.implicit", "NativeControl.Expected", "NATIVE_BINDER_MISMATCH"),
        ("wrong-proposition", "NativeControl.positive", "NativeControl.Wrong", "M27 exact elaborated type mismatch"),
        ("wrong-exponent-domain", "NativeControl.realExponent", "NativeControl.NaturalExponent", "M27 exact elaborated type mismatch"),
    ]
    return [(label, base + BINDERS + rigid(root, expected), failure)
            for label, root, expected, failure in cases]


def alternate_source(rows):
    # Root names and modules are validated constants selected from frozen JSON.
    pairs = ",\n".join("    (`" + r["file"].removesuffix(".lean").replace("/", ".") +
                         ", `" + r["root"] + ")" for r in rows)
    return r'''import Lean4Lean.Replay
open Lean Lean4Lean.Replay

-- Run the positive serialized payload through the full independent replay.
-- Replay the negative payload's dependencies in a separate fresh environment,
-- then check its exact declaration with the same independent kernel primitive.
-- Match the raw exception before the pinned replay wrapper's expression formatter
-- can access absent extensions.
unsafe def exportControls : IO Unit := do
  Lean.withImportModules #[`Init] {} (trustLevel := 0) fun env => do
    let good := `NativeExportControl.valid
    let bad := `NativeExportControl.invalid
    let valid : ConstantInfo := .thmInfo {
      name := good, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
    let invalid : ConstantInfo := .thmInfo {
      name := bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
    let constants := env.constants.map₁.insert good valid |>.insert bad invalid
    let ctx : Lean4Lean.Replay.Context := { newConstants := constants, checkQuot := false }
    let (n, _) ← replay ctx (.empty `NativeExportControl) (some good)
    if n == 0 then throw <| IO.userError "empty positive export replay"
    IO.println s!"NATIVE_VALID_EXPORT_PASS {n}"
    let (_, withFalse) ← replay ctx (.empty `NativeExportControl) (some ``False)
    let (_, ready) ← replay ctx withFalse (some ``True.intro)
    let .thmInfo expected := invalid | throw <| IO.userError "invalid export is not a theorem"
    match Lean4Lean.addDecl ready (.thmDecl expected) true (fuel := ctx.fuel) with
    | .error (.declTypeMismatch _ (.thmDecl actual) foundType) =>
      unless actual.name == bad && actual.levelParams == expected.levelParams &&
          actual.type == mkConst ``False && actual.value == mkConst ``True.intro &&
          foundType == mkConst ``True do
        throw <| IO.userError "independent checker returned a different declaration type mismatch"
    | .error _ => throw <| IO.userError "invalid export failed for a different kernel reason"
    | .ok _ => throw <| IO.userError "independent kernel accepted invalid proof payload"
    IO.println "NATIVE_INVALID_EXPORT_REJECTED"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  exportControls
  let roots : List (Name × Name) := [
''' + pairs + r''']
  for (moduleName, root) in roots do
    let n ← replayFromFresh moduleName (verbose := false) (decl := some root)
    if n == 0 then throw <| IO.userError s!"empty alternate replay: {root}"
    IO.println s!"NATIVE_ALTERNATE_PASS {root} {n}"
  return 0
'''

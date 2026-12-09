"""Fresh compact-epoch qualification of five additive S34 scalar helpers."""
import argparse
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import traceback

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PREFIX = "Zeta23Arithmetic.Research.Step4Compression.S34."
MODULE = PREFIX + "JointBudgetReceivers"
SOURCE = "Zeta23Arithmetic/Research/Step4Compression/S34/JointBudgetReceivers.lean"
FIXTURE = "verification/step4-pr333/expected/JointBudgetReceiversExpected.lean"
WORKFLOW = ".github/workflows/step4-s34-joint-budget-isolated.yml"
FMODULE = "Step4PR333Expected.JointBudgetReceiversExpected"
FPREFIX = "Step4PR333Expected.JointBudgetReceivers."
FREEZE = "5793b631385bc572190119453e1bfef29d4703e1"
FIXTURE_BLOB = "c13e87fac41ef576df235bab754c906253cab30b"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
COMPILER_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ROWS = [
    ("joint_defect_quotient_budgets_of_common_price", "CommonPrice"),
    ("joint_quotient_budget_of_rank_cap", "QuotientRankCap"),
    ("joint_budget_equivalence_of_price_eq", "PriceEquality"),
    ("joint_budgets_of_common_index_cap", "IndexCap"),
    ("joint_remainder_bound_of_common_height", "Remainder"),
]
ROOTS = [(PREFIX + name, MODULE) for name, _ in ROWS]
HELPERS = {
    "Step4Closure.lean": "da60be30a33363cf6d116c7e1dcf50b91a337ce4",
    "closure_successor.py": "660fdd83f6673883c2fc8c7831f2084ad2bbd853",
    "intake_successor.py": "8ea706a61322051ea0aed725df20e862716cda11",
    "intake_gate.py": "e738732a20f9ed531155f09082520ddc26e30fe2",
    "m36_policy.py": "b64ded2ba1b3d9295cef33c1347ba12256b1f3e5",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])


BINDERS = r'''
open Lean Elab Command Meta
private partial def s34CompareBinders (actual wanted : Expr) : MetaM Nat := do
  let a ← Meta.whnf actual
  let w ← Meta.whnf wanted
  match a, w with
  | .forallE nm da ba bia, .forallE _ dw bw biw =>
    unless bia == biw do throwError "S34_BINDER_MISMATCH"
    unless ← Meta.isDefEq da dw do throwError "S34_BINDER_DOMAIN_MISMATCH"
    Meta.withLocalDecl nm bia da fun v => do
      let n ← s34CompareBinders (ba.instantiate1 v) (bw.instantiate1 v)
      return n + 1
  | .forallE .., _ => throwError "S34_BINDER_ARITY_MISMATCH"
  | _, .forallE .. => throwError "S34_BINDER_ARITY_MISMATCH"
  | _, _ =>
    unless ← Meta.isDefEq a w do throwError "S34_RESULT_MISMATCH"
    return 0
'''


def binder_check(root, expected):
    return f'''
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `{root}
  let e ← getConstInfo `{expected}
  unless c.numLevelParams == e.numLevelParams do throwError "S34_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "s34RigidUniverse") i)
  let actual ← Meta.inferType (mkConst `{root} levels)
  let n ← s34CompareBinders actual (mkConst `{expected} levels)
  logInfo m!"S34_BINDER_SIGNATURE_PASS {root} {{n}}"
'''


def qualify(work, out):
    out.mkdir(parents=True, exist_ok=True)
    require(not work.exists(), "work directory must be fresh")
    work.mkdir(parents=True)
    commands = []
    env = os.environ.copy()
    env["MATHLIB_CACHE_DIR"] = str(work / "cache")
    env["LAKE_ARTIFACT_CACHE"] = "false"
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env["LEAN_NUM_THREADS"] = "2"

    def run(tag, args, cwd=REPO, environment=None, reject=None):
        log = out / (tag + ".log")
        print("START", tag, flush=True)
        with log.open("wb") as stream:
            result = subprocess.run(args, cwd=cwd, env=environment or env,
                                    stdout=stream, stderr=subprocess.STDOUT)
        commands.append({"tag": tag, "argv": list(map(str, args)), "exit_code": result.returncode,
                         "log_sha256": digest(log)})
        save(out / "commands.json", commands)
        text = log.read_text(errors="replace")
        if reject is None:
            require(result.returncode == 0, tag + " failed:\n" + text[-10000:])
        else:
            require(result.returncode != 0 and reject in text,
                    tag + " did not reject for the expected reason:\n" + text[-10000:])
        print("PASS", tag, flush=True)
        return text

    head = git("rev-parse", "HEAD").decode().strip()
    tree = git("rev-parse", "HEAD^{tree}").decode().strip()
    require(not os.getenv("GITHUB_SHA") or head == os.environ["GITHUB_SHA"], "wrong run head")
    require(not git("status", "--porcelain", "--untracked-files=no").strip(), "dirty tracked source")
    paths = [SOURCE, FIXTURE, WORKFLOW, str(Path(__file__).relative_to(REPO))]
    paths += ["verification/step4-pr333/" + name for name in HELPERS]
    inventory = {}
    for path in paths:
        data = (REPO / path).read_bytes()
        require(data == git("show", "HEAD:" + path), "working bytes differ from HEAD: " + path)
        inventory[path] = {"git_blob": blob(data), "sha256": hashlib.sha256(data).hexdigest()}
    for name, expected_blob in HELPERS.items():
        require(blob((HERE / name).read_bytes()) == expected_blob, "changed audited helper: " + name)
    frozen = git("show", FREEZE + ":" + FIXTURE)
    require(blob(frozen) == FIXTURE_BLOB and frozen == (REPO / FIXTURE).read_bytes(),
            "fixture differs from its independent freeze")
    require(not git("ls-tree", FREEZE, "--", SOURCE).strip(), "candidate preceded fixture freeze")
    source_text = (REPO / SOURCE).read_text()
    source_imports = [x.strip() for x in source_text.splitlines() if x.strip().startswith("import ")]
    require(source_imports == ["import Mathlib.Data.Real.Basic", "import Mathlib.Tactic.Linarith"],
            "unexpected scalar imports")
    require("Zeta23Arithmetic" not in (REPO / FIXTURE).read_text(), "fixture depends on candidate namespace")
    save(out / "inputs.json", {"head": head, "tree": tree, "fixture_freeze": FREEZE,
        "sources": inventory, "mathlib": MATHLIB, "run_id": os.getenv("GITHUB_RUN_ID"),
        "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"), "mode": os.getenv("CHECK_MODE"),
        "original_contract_discharge": [], "supplier_promotions": 0})

    from intake_successor import challenge, MARKER
    from m36_policy import parse_axiom_report
    from closure_successor import outputs, CHANNELS

    version = run("compiler", ["lean", "--version"])
    require("4.35.0" in version and COMPILER_COMMIT in version, "wrong compiler binary")
    compiler_binary = Path(shutil.which("lean")).resolve()
    ml = work / "mathlib"
    run("mathlib-init", ["git", "init", str(ml)])
    run("mathlib-remote", ["git", "remote", "add", "origin",
                         "https://github.com/leanprover-community/mathlib4.git"], ml)
    run("mathlib-fetch", ["git", "fetch", "--depth", "1", "origin", MATHLIB], ml)
    run("mathlib-checkout", ["git", "checkout", "--detach", MATHLIB], ml)
    require((ml / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
            "wrong Mathlib compiler pin")
    manifest_hash = digest(ml / "lake-manifest.json")
    run("narrow-mathlib-cache", ["lake", "exe", "cache", "get",
                               "Mathlib/Data/Real/Basic.lean", "Mathlib/Tactic/Linarith.lean"], ml)
    require(digest(ml / "lake-manifest.json") == manifest_hash, "Mathlib manifest changed")
    require(run("mathlib-head", ["git", "rev-parse", "HEAD"], ml).strip() == MATHLIB,
            "wrong Mathlib checkout")
    packages = {}
    for package in json.loads((ml / "lake-manifest.json").read_text())["packages"]:
        if package["type"] != "git":
            continue
        package_path = ml / ".lake/packages" / package["name"]
        got = run("package-" + package["name"], ["git", "rev-parse", "HEAD"], package_path).strip()
        require(got == package["rev"], "dependency revision changed: " + package["name"])
        packages[package["name"]] = got
    lean_path = run("lean-path", ["lake", "env", "printenv", "LEAN_PATH"], ml).strip()
    stage, objects = work / "source", work / "objects"
    stage.mkdir()
    objects.mkdir()
    compile_env = env.copy()
    compile_env["LEAN_PATH"] = str(objects) + os.pathsep + lean_path

    def compile_source(module, data, tag):
        path = stage / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        obj = objects / (module.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists(), "inherited candidate object")
        run(tag, ["lean", "--root=" + str(stage), "-o", str(obj), str(path)], ml, compile_env)
        require(obj.exists(), "missing new object: " + module)
        return obj

    compile_source(FMODULE, frozen, "compile-independent-fixture")
    compile_source(MODULE, (REPO / SOURCE).read_bytes(), "compile-candidate")
    compile_source("Step4Closure", (HERE / "Step4Closure.lean").read_bytes(),
                   "compile-four-channel-extractor")
    probe = out / "ExactTypes.lean"
    text = "import Lean\nimport " + MODULE + "\nimport " + FMODULE + "\n" + BINDERS
    for name, expected in ROWS:
        root, target = PREFIX + name, FPREFIX + expected
        text += "\nexample : " + target + " := @" + root + "\n"
        text += challenge(root, target) + binder_check(root, target)
        text += "\nset_option pp.universes false\n#print axioms " + root + "\n"
    probe.write_text(text)
    log = run("exact-types-binders-axioms", ["lean", str(probe)], ml, compile_env)
    require(log.count(MARKER) == len(ROWS) and
            log.count("S34_BINDER_SIGNATURE_PASS ") == len(ROWS),
            "missing exact-type or binder comparison")
    axioms = {root: parse_axiom_report(root, log) for root, _ in ROOTS}
    require(all(value is not None for value in axioms.values()), "unapproved or missing axiom report")

    # Actual Lean controls: a valid theorem, a wrong proposition, and an implicit binder.
    control = '''
namespace S34Control
def Expected : Prop := ∀ n : Nat, n = n
def Wrong : Prop := False
theorem good (n : Nat) : n = n := rfl
theorem implicitArg {n : Nat} : n = n := rfl
end S34Control
'''
    control_prefix = "import Lean\n" + BINDERS + control
    positive = out / "PositiveControl.lean"
    positive.write_text(control_prefix + challenge("S34Control.good", "S34Control.Expected") +
                        binder_check("S34Control.good", "S34Control.Expected"))
    run("positive-control", ["lean", str(positive)], ml, compile_env)
    negative = out / "WrongTypeControl.lean"
    negative.write_text(control_prefix + challenge("S34Control.good", "S34Control.Wrong"))
    run("wrong-type-control", ["lean", str(negative)], ml, compile_env,
        "M27 exact elaborated type mismatch")
    negative = out / "ImplicitBinderControl.lean"
    negative.write_text(control_prefix + challenge("S34Control.implicitArg", "S34Control.Expected") +
                        binder_check("S34Control.implicitArg", "S34Control.Expected"))
    run("binder-control", ["lean", str(negative)], ml, compile_env, "S34_BINDER_MISMATCH")

    boundary = out / "MathematicalControls.lean"
    boundary.write_text("import " + MODULE + '''
import Mathlib.Tactic.NormNum
example : (1:ℝ) ≤ 2 ∧ ¬((1:ℝ)*(-1) ≤ 2*(-1)) := by norm_num
example : (0:ℝ)*1 ≤ 0*0 ∧ ¬((1:ℝ) ≤ 0) := by norm_num
example : (∃ n : ℕ, n=0) ∧ (∃ n : ℕ, n=1) ∧ ¬∃ n : ℕ, n=0 ∧ n=1 := by
  refine ⟨⟨0,rfl⟩,⟨1,rfl⟩,?_⟩
  rintro ⟨n,h0,h1⟩
  rcases h0 with rfl
  exact Nat.zero_ne_one h1
''')
    run("mathematical-boundary-controls", ["lean", str(boundary)], ml, compile_env)

    graph = out / "dependency-closure.jsonl"
    driver = out / "Closure.lean"
    driver.write_text("import Step4Closure\nimport " + MODULE +
        "\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
        "  Step4Closure.exportClosure #[\n" +
        ",\n".join("    (`" + root + ", `" + origin + ")" for root, origin in ROOTS) +
        "\n  ] " + json.dumps(str(graph)) + "\n")
    run("actual-four-channel-closure", ["lean", "--tstack=400000", str(driver)], ml, compile_env)
    closure = outputs(graph, ROOTS)
    rows = [json.loads(line) for line in graph.read_text().splitlines()]
    controls = []
    mutation = out / "RejectedClosureControl.jsonl"

    def reject_graph(label, altered):
        mutation.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in altered))
        try:
            outputs(mutation, ROOTS)
        except (ValueError, KeyError) as error:
            controls.append({"name": label, "rejected": True, "reason": str(error),
                             "sha256": digest(mutation)})
        else:
            raise ValueError("closure mutation was accepted: " + label)

    for channel in CHANNELS:
        changed = copy.deepcopy(rows)
        del changed[0][channel]
        reject_graph("missing-" + channel, changed)
    changed = copy.deepcopy(rows)
    next(row for row in changed if row.get("name") == ROOTS[0][0])["kind"] = "AXIOM"
    reject_graph("unapproved-axiom", changed)
    changed = copy.deepcopy(rows)
    changed[0]["module"] = "Unapproved.Source"
    reject_graph("unapproved-origin", changed)
    changed = copy.deepcopy(rows)
    row = next(row for row in changed if row.get("name") == ROOTS[0][0])
    row["value_refs"] = sorted(set(row["value_refs"]) | {"S34Missing.Dependency"})
    reject_graph("unresolved-dependency", changed)
    require(parse_axiom_report(ROOTS[0][0],
        "'" + ROOTS[0][0] + "' depends on axioms: [sorryAx]\n") is None,
        "axiom parser accepts forbidden axiom")
    save(out / "negative-controls.json", controls)
    for path in paths:
        require(digest(REPO / path) == inventory[path]["sha256"], "source drift after proof checks")
    object_hashes = {str(p.relative_to(objects)): digest(p) for p in objects.rglob("*") if p.is_file()}
    receipt = {"schema": "S34_ADDITIVE_SCALAR_QUALIFICATION_V1", "head": head, "tree": tree,
        "fixture_freeze": FREEZE, "fixture_blob": FIXTURE_BLOB, "compiler": version.strip(),
        "compiler_binary_sha256": digest(compiler_binary),
        "compiler_archive_sha256": "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
        "mathlib": MATHLIB, "mathlib_manifest_sha256": manifest_hash, "packages": packages,
        "source_inventory": inventory, "object_hashes": object_hashes, "axioms": axioms,
        "closure": closure, "stock": "PASS", "exact_types": "PASS", "binder_signatures": "PASS",
        "negative_controls": "PASS", "mathematical_controls": "PASS", "alternate_kernel": "NOT_RUN",
        "scope": "FIVE_NEW_SCALAR_SUPPORT_THEOREMS_ONLY", "original_contract_discharge": [],
        "supplier_promotions": 0, "scientific_admission": False,
        "run_id": os.getenv("GITHUB_RUN_ID"), "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"),
        "mode": os.getenv("CHECK_MODE"), "optimized_python": not __debug__}
    save(out / "receipt.json", receipt)
    with graph.open("rb") as src, gzip.open(str(graph) + ".gz", "wb") as dst:
        shutil.copyfileobj(src, dst)
    graph.unlink()
    mutation.unlink()
    print(json.dumps({"stock": "PASS", "roots": len(ROOTS),
                      "declarations": closure["declarations"], "scope": receipt["scope"]}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        qualify(args.work.resolve(), args.out.resolve())
    except Exception:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "failure.txt").write_text(traceback.format_exc())
        raise

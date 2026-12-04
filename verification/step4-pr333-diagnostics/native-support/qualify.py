"""Replay frozen native Step 4 support roots on the sealed production source."""
import argparse
from collections import defaultdict
from functools import cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys

SOURCE = "dc7d35d76162190147fd8d7cfb65a25f470be164"
TREE = "3c3877d835ea8b4ae9d5037da0ff5eb1f2ee4b9e"
REPO = Path.cwd()
POLICY = REPO / "verification/step4-pr333"
sys.path.insert(0, str(POLICY))
import closure_successor as closure
import replay_successor as replay
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require

SHARDS = 8
CHECKER = ("5518bf83860bab48e8d53f1f447cdd6c50c30c3f", "f6dc8afe8c916c03f89fe94a4ae7150da28f9e37",
           "76e1c118b0700b4ceafe99532e887d6431625e1a")
EXISTING = {"S5.00a", "S5.00b"}
DRIVER = Path(__file__).with_name("alternate.lean")
MODULE_LINE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)\s*(?:--.*)?$", re.M)
PROJECT = ("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")

def read(path):
    return json.loads(path.read_bytes())

def save(path, value):
    replay.write_json(path, value)

def git_oid(path):
    return subprocess.check_output(["git", "hash-object", str(path)], text=True).strip()

def source_roots():
    require(replay.revision("HEAD") == SOURCE and replay.revision("HEAD^{tree}") == TREE, "wrong production checkout")
    def frozen(name):
        return replay.frozen_json(replay.M39_HEAD, name)
    registry = frozen("CONTRACTS.json")
    rows, _, _ = replay.select_scope(frozen("CANDIDATES.json"), frozen("RESEARCH_EXTENSION_CONTRACTS.json"),
                                      frozen("M15_M22_INTAKE.json"), registry, "native", "original")
    successor = replay.frozen_json(SOURCE, "S504D_REAL_CONTRACT.json")
    rows = replay.select_real_exponent_successor(rows, registry, successor)
    mandatory = set(registry["support_acceptance"]["mandatory_all_units"])
    policy = {u["unit_id"]: u for u in registry["units"]}
    require({r["unit_id"] for r in rows if r.get("unit_id") in EXISTING} == EXISTING, "native join population changed")
    selected = [r for r in rows if r.get("unit_id") in mandatory - EXISTING]
    require(len(selected) == len({r["root"] for r in selected}) == 44 and
            len({r["unit_id"] for r in selected}) == 43, "native support denominator changed")
    for row in selected:
        unit = policy[row["unit_id"]]
        require(unit["role"] in {"SUPPORT_PROOF", "CONDITIONAL_PROOF"} and unit["support_release_required"],
                "unexpected admission role")
        row["requires_proofs"] = unit["requires_proofs"]
        row["requires_target_definitions"] = unit["requires_target_definitions"]
    return selected

def groups(rows):
    # Keep roots from the same candidate module together and balance by root count.
    modules = defaultdict(list)
    for row in rows:
        modules[row["file"]].append(row)
    shards = [[] for _ in range(SHARDS)]
    for path in sorted(modules, key=lambda k: (-len(modules[k]), k)):
        min(shards, key=len).extend(sorted(modules[path], key=lambda r: r["root"]))
    return shards

@cache
def project_inputs(stage, path):
    blob = replay.revision(f"{SOURCE}:{path}")
    require(git_oid(stage / path) == blob, "project source differs: " + path)
    imports = MODULE_LINE.findall((stage / path).read_text())
    return blob, [m.replace(".", "/") + ".lean" for m in imports if m.startswith(PROJECT)]

def cone(stage, source, scope_policy):
    """Only actual project ancestors of this candidate may appear in its compiler graph."""
    origins = {}
    pending = [source]
    while pending:
        path = pending.pop()
        module = replay.module(path)
        if module in origins:
            continue
        require(replay.permitted_source(path, "native", "original", scope_policy), "excluded origin: " + module)
        blob, imported = project_inputs(stage, path)
        origins[module] = blob
        pending.extend(imported)
    return origins

def check_graph(path, root, module, origins):
    receipt = closure.outputs(path, [(root, module)], native_source_joins=True)
    observed = {}
    with path.open() as stream:
        for line in stream:
            record = json.loads(line)
            origin = record.get("module", "")
            if origin.startswith(PROJECT):
                require(origin in origins, "project declaration outside the candidate import graph: " + origin)
                observed[origin] = origins[origin]
    receipt["observed_project_blobs"] = observed
    return receipt

def count_alternate(log, root, module):
    markers = [line for line in log.splitlines() if line.startswith("NATIVE_FRESH ")]
    require(len(markers) == 1, "missing or duplicate alternate receipt")
    match = re.fullmatch("NATIVE_FRESH " + re.escape(module) + " " + re.escape(root) + r" ([1-9][0-9]*)", markers[0])
    require(match is not None, "wrong alternate root, module or count")
    return int(match.group(1))

def invoke(stage, logfile, argv):
    with logfile.open("wb") as stream:
        proc = subprocess.run(argv, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError(f"{logfile.name} failed ({proc.returncode}):\n" + logfile.read_text(errors="replace")[-3500:])

def perform(stage, out, shard):
    selected = groups(source_roots())[shard]
    context = read(out / "successor-inputs.json")
    require([context[k] for k in ("head", "tree", "purpose", "scope", "epoch")] ==
            [SOURCE, TREE, "independent-repeat", "original", "native"], "wrong staged source")
    profile = replay.direct_elaboration_profile("native", (stage / "lakefile.toml").read_bytes())
    require(context["direct_elaboration_resources"] == profile, "wrong resource profile")
    inventory = read(out / "stage-inventory.json")
    require(replay.tracked_inventory(stage) == inventory, "stage changed")
    require(tuple((out / "lean4lean-pins.txt").read_text().splitlines()) == CHECKER, "checker pins differ")
    source_policy = replay.frozen_json(replay.M39_HEAD, "M24_M26_INTAKE.json")
    build = stage / ".lake/build/lib/lean"
    checker = Path(os.environ["STEP4_CHECKER"]) / ".lake/build/lib/lean"
    audit = out / "extractor"
    audit.mkdir()
    invoke(stage, out / "lean-version.log", ["lake", "env", "lean", "--version"])
    require("4.33.0-rc2" in (out / "lean-version.log").read_text(), "wrong Lean binary")
    invoke(stage, out / "closure-build.log", ["lake", "env", "lean", f"--root={POLICY}", "-o",
           str(audit / "Step4Closure.olean"), str(POLICY / "Step4Closure.lean")])
    shared_files = ["source-identity.json", "successor-inputs.json", "stage-inventory.json", "lean-version.log",
                    "lean4lean-pins.txt", "checker-canary.json"]
    binding = dict(source=SOURCE, tree=TREE, workflow=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
                   attempt=os.environ["GITHUB_RUN_ATTEMPT"], job=os.environ["GITHUB_JOB"], shard=shard,
                   checker=CHECKER, alternate_driver=closure.sha256(DRIVER),
                   dependency_extractor=closure.sha256(POLICY / "Step4Closure.lean"),
                   inputs={k: closure.sha256(out / k) for k in shared_files})
    def object_for(path):
        return build / Path(path).with_suffix(".olean")

    @cache
    def compile_module(module):
        # Native project modules are in the pinned Zeta23 Lake library.
        invoke(stage, out / ("build-" + module + ".log"), ["lake", "build", "+" + module])

    @cache
    def fixture_projects(name):
        projects = set()
        imports = MODULE_LINE.findall((stage / replay.expected_stage_path(name)).read_text())
        for mod in imports:
            if mod.startswith("Step4PR333Expected."):
                projects.update(fixture_projects(mod.split(".")[1]))
            elif mod.startswith(PROJECT):
                projects.update(cone(stage, mod.replace(".", "/") + ".lean", source_policy))
        return projects

    @cache
    def fixture_for(name):
        path = replay.expected_stage_path(name)
        origin = context["expected_type_sources"][name]
        blob = replay.revision(origin + ":" + replay.expected_repo_path(name))
        require(git_oid(stage / path) == blob, "wrong expected fixture: " + name)
        for mod in MODULE_LINE.findall((stage / path).read_text()):
            if mod.startswith("Step4PR333Expected."):
                fixture_for(mod.split(".")[1])
            elif mod.startswith(PROJECT):
                compile_module(mod)
        obj = object_for(path)
        obj.parent.mkdir(parents=True, exist_ok=True)
        invoke(stage, out / ("fixture-" + name + ".log"),
               ["lake", "env", "lean", *replay.direct_elaboration_args(path, profile), "-o", str(obj), path])
        return origin, blob

    faults = {}
    passed = []
    for row in selected:
        root, src, expected = row["root"], row["file"], row["expected"]
        module = replay.module(src)
        folder = out / root
        folder.mkdir()
        try:
            origins = cone(stage, src, source_policy)
            name = replay.expected_name(row)
            require(module not in fixture_projects(name), "frozen fixture imports its candidate module")
            freeze, expected_blob = fixture_for(name)
            compile_module(module)
            inputs = [object_for(src), object_for(replay.expected_stage_path(name))]
            hashes = [closure.sha256(p) for p in inputs]
            stock = folder / "Check.lean"
            stock.write_text(f"import Lean\nimport {module}\nimport Step4PR333Expected.{name}\n"
                             + f"example : {expected} := @{root}\n" + challenge(root, expected)
                             + f"\nset_option pp.universes false\n#print axioms {root}\n")
            invoke(stage, folder / "stock.log", ["lake", "env", "lean", str(stock)])
            txt = (folder / "stock.log").read_text()
            axioms = parse_axiom_report(root, txt)
            require(txt.count(MARKER) == 1 and axioms is not None, "frozen type or axiom challenge failed")
            graph = folder / "closure.jsonl"
            exporter = folder / "Export.lean"
            exporter.write_text(f"import Mathlib\nimport Step4Closure\nimport {module}\n"
                                + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\n"
                                + f"run_cmd Step4Closure.exportClosure #[(`{root}, `{module})] "
                                + json.dumps(str(graph)) + " true\n")
            lean = ["lake", "env", "bash", "-c", 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', "_"]
            invoke(stage, folder / "closure.log", [*lean, str(audit), str(exporter)])
            summary = check_graph(graph, root, module, origins)
            invoke(stage, folder / "alternate.log", [*lean, str(checker), "--run", str(DRIVER), module, root])
            count = count_alternate((folder / "alternate.log").read_text(), root, module)
            require(hashes == [closure.sha256(p) for p in inputs], "stock objects changed before alternate receipt")
            save(folder / "evidence.json", dict(binding, unit=row["unit_id"], root=root, module=module,
                 expected=expected, fixture_freeze=freeze, expected_blob=expected_blob, candidate_blob=origins[module],
                 contract_version=row.get("contract_version"), requires_proofs=row["requires_proofs"],
                 requires_target_definitions=row["requires_target_definitions"], object_sha256=hashes[0],
                 expected_object_sha256=hashes[1], axioms=axioms, closure=summary, lean4lean_declarations=count,
                 logs={k: closure.sha256(folder / k) for k in ("Check.lean", "stock.log", "Export.lean",
                      "closure.log", "alternate.log")}, release_accepted=False))
            passed.append(root)
        except (ValueError, OSError, subprocess.CalledProcessError) as err:
            faults[root] = str(err)
            print(root, err, flush=True)
    require(replay.tracked_inventory(stage) == inventory, "stage mutated during qualification")
    save(out / "native-shard.json", dict(binding, roots=[r["root"] for r in selected], passed=passed, failures=faults))
    require(not faults, f"{len(faults)} of {len(selected)} native roots failed")

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("shard", type=int, choices=range(SHARDS))
    args = cli.parse_args()
    perform(args.stage.resolve(), args.out.resolve(), args.shard)

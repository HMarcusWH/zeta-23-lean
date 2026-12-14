#!/usr/bin/env python3
"""Exact-head host qualification for all 48 mandatory native roots.

prepare -> stock (fresh project objects + full closure) -> alternate;
compare consumes two completed stock directories. A same-cache repeat is
explicitly distinguished from an independently rebuilt dependency repeat.
No command admits a supplier, terminal or global claim.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import shutil
import traceback

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1]
REPO = VERIFY.parents[1]
sys.path[:0] = [str(HERE), str(HERE.parent), str(VERIFY), str(REPO)]
from execution_identity import host_identity, different_hosts
import replay_successor as inherited
from scope import (load, supplemental, s1_generic, blob, require, SUPPLEMENTAL_COMMIT,
                   SUPPLEMENTAL_FILE, SUPPLEMENTAL_FIXTURE, recovered, RECOVERED_DIR,
                   RECOVERED_FIXTURES, RECOVERED_ROOTS)
from checks import (BINDERS, rigid, positive_reports, negative_probes,
                    audit_graph, alternate_source, alternate_reports, negative_result)

HOST_LEAN = "leanprover/lean4:v4.33.0-rc2"
HOST_MATHLIB = "51e6992efd06126df61a496bebf8f49482a4e129"
CHECKER_COMMIT = "5518bf83860bab48e8d53f1f447cdd6c50c30c3f"
CHECKER_TREE = "f6dc8afe8c916c03f89fe94a4ae7150da28f9e37"
CHECKER_REPLAY_BLOB = "c311f8b6218e4b06f90c341b4a5c918ee6a49cfa"
CHECKER_BATTERIES = "76e1c118b0700b4ceafe99532e887d6431625e1a"
SCHEMA = "PR333_NATIVE_FULL_SCOPE_V2"
MANDATORY_PARTITIONS = tuple(f"mandatory-part-{index}" for index in range(8))


def mandatory_partition(rows, name):
    require(name in MANDATORY_PARTITIONS, "unknown mandatory partition")
    ordered = sorted(rows, key=lambda row: row["root"])
    require(len(ordered) == len({row["root"] for row in ordered}) == 48 and
            len({row["unit_id"] for row in ordered}) == 46,
            "partitioning requires the unchanged 48-root/46-unit denominator")
    return ordered[MANDATORY_PARTITIONS.index(name)::len(MANDATORY_PARTITIONS)]


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args],
                                   env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})


def revision(repo, ref):
    return git(repo, "rev-parse", ref).decode().strip()


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def rows_for(repo, scope):
    mandatory, data = load(repo)
    if scope in MANDATORY_PARTITIONS:
        rows = mandatory_partition(mandatory, scope)
    elif scope in RECOVERED_ROOTS:
        rows = recovered(scope)
    else:
        require(scope in {"mandatory", "cofactor", "s1-generic"}, "unsupported host scope")
        rows = mandatory if scope == "mandatory" else s1_generic(data) if scope == "s1-generic" else supplemental()
    return sorted(rows, key=lambda r: r["root"]), data


def stage_sources(stage):
    return {p.relative_to(stage).as_posix(): digest(p) for p in sorted(stage.rglob("*.lean"))
            if ".lake" not in p.relative_to(stage).parts and ".git" not in p.relative_to(stage).parts}


def object_inventory(directory):
    return {p.relative_to(directory).as_posix(): digest(p) for p in sorted(directory.rglob("*"))
            if p.is_file() and any(s in p.name for s in (".olean", ".ilean", ".so", ".a"))}


def require_fresh_build(directory, label):
    require(not directory.is_symlink(), label + " build directory is a symlink")
    require(not any(p.is_file() for p in directory.rglob("*.olean*")),
            label + " contains inherited Lean objects")


def checked_json(out, name, expected_digest):
    path = out / name
    require(digest(path) == expected_digest, "retained artifact changed: " + name)
    return json.loads(path.read_bytes())


def command_succeeded(commands, expected):
    matches = [c for c in commands if c["command"] == expected]
    require(len(matches) == 1 and matches[0]["exit_code"] == 0,
            "missing, repeated or unsuccessful required command: " + repr(expected))
    return matches[0]


def verify_dependency_artifacts(out, environment, commands, live_stage=None):
    objects = checked_json(out, "dependency-objects.json", environment["package_object_inventory_sha256"])
    require(len(objects) == environment["package_object_count"] and bool(objects),
            "dependency object population differs")
    require(all(not Path(name).is_absolute() and ".." not in Path(name).parts and
                isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value)
                for name, value in objects.items()), "invalid dependency inventory entry")
    if live_stage is not None:
        require(object_inventory(live_stage / ".lake/packages") == objects, "dependency objects changed after stock")
    if environment["object_provenance"] == "BUILT_FROM_CLEAN_PINNED_SOURCES":
        before = checked_json(out, "dependency-before-build.json", environment["before_build_sha256"])
        require(before == {"schema": "PR333_NATIVE_CLEAN_DEPENDENCY_INPUTS_V1",
                           "packages": environment["packages"], "inherited_object_count": 0},
                "dependency rebuild did not begin with the recorded clean sources")
        command_succeeded(commands, ["lake", "build", "Mathlib"])
    else:
        require(environment["object_provenance"] == "INHERITED_OBJECTS_INVENTORIED_NOT_AUTHENTICATED",
                "unknown dependency provenance")
    runtime = environment["runtime_authentication"]
    if isinstance(runtime, dict):
        from authenticate_runtime import validate_bundle
        path = out / "runtime-authentication/runtime-receipt.json"
        require(digest(path) == runtime["receipt_sha256"], "runtime authentication receipt changed")
        record = validate_bundle(path)
        require(runtime["status"] == "PASS" and runtime["members_sha256"] == record["members_sha256"] and
                record["installed_root"] == environment["lean_prefix"], "runtime authentication binding differs")
        members = [json.loads(line) for line in path.with_name("runtime-members.jsonl").read_text().splitlines()]
        require([m["installed_sha256"] for m in members if m["path"] == "bin/lean"] ==
                [environment["lean_executable_sha256"]], "executed Lean differs from authenticated artifact")
    else:
        require(runtime == "PINNED_VERSION_AND_EXECUTABLE_HASH_ONLY", "unknown runtime authentication status")


def exact_epoch(stage):
    require((stage / "lean-toolchain").read_text().strip() == HOST_LEAN, "host compiler epoch differs")
    manifest = json.loads((stage / "lake-manifest.json").read_bytes())
    packages = manifest["packages"]
    require(len(packages) == len({p["name"] for p in packages}), "duplicate package record")
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [HOST_MATHLIB],
            "host Mathlib pin differs")
    return packages


def bind_repo(repo, scope):
    rows, data = rows_for(repo, scope)
    head, tree = revision(repo, "HEAD"), revision(repo, "HEAD^{tree}")
    require(not git(repo, "diff", "--name-only", "HEAD"), "source checkout has tracked edits")
    inherited.REPO = repo
    expected_sources = inherited.authenticate_expected_sources(
        data["CANDIDATES"]["expected_type_sources"], head, inherited.SLOW_ORDER_FREEZE)
    real = data["S504D_REAL_CONTRACT"]
    expected_sources[real["expected_file"]] = inherited.authenticate_research_intake(head, real)
    fixtures = {}
    if scope in RECOVERED_ROOTS:
        for name in sorted({r["expected_file"] for r in rows}):
            freeze, expected_blob = RECOVERED_FIXTURES[name]
            path = RECOVERED_DIR + name + ".lean"
            raw = (repo / path).read_bytes()
            require(blob(raw) == expected_blob and
                    git(repo, "merge-base", freeze, head).decode().strip() == freeze and
                    raw == git(repo, "show", f"{freeze}:{path}") == git(repo, "show", f"{head}:{path}"),
                    "supplemental expectation or ancestry differs: " + name)
            fixtures[name] = {
                "path": path, "stage_path": name + ".lean", "commit": freeze,
                "blob": blob(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                "provenance": "SUPPLEMENTAL_LITERAL_RECONSTRUCTION_AFTER_ORIGINALS"}
    elif scope != "cofactor":
        for name in sorted({r["expected_file"] for r in rows}):
            path = inherited.expected_repo_path(name)
            freeze = expected_sources[name]
            source = git(repo, "show", f"{freeze}:{path}")
            require(source == (repo / path).read_bytes() == git(repo, "show", f"{head}:{path}"),
                    "fixture differs from its authenticated freeze: " + path)
            fixtures[name] = {"path": path, "stage_path": inherited.expected_stage_path(name),
                              "commit": freeze, "blob": blob(source),
                              "sha256": hashlib.sha256(source).hexdigest()}
    else:
        require(subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor",
                                SUPPLEMENTAL_COMMIT, head]).returncode == 0,
                "cofactor donor is not in final-source ancestry")
        for path in (SUPPLEMENTAL_FILE, SUPPLEMENTAL_FIXTURE):
            require((repo / path).read_bytes() == git(repo, "show", f"{SUPPLEMENTAL_COMMIT}:{path}"),
                    "supplemental donor source changed: " + path)
        raw = (repo / SUPPLEMENTAL_FIXTURE).read_bytes()
        fixtures["S5PCofactorBudgetExpected"] = {
            "path": SUPPLEMENTAL_FIXTURE, "stage_path": "S5PCofactorBudgetExpected.lean",
            "commit": SUPPLEMENTAL_COMMIT, "blob": blob(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "provenance": "SUPPLEMENTAL_LITERAL_EXPECTATION_NOT_ORIGINAL_REGISTRY_FREEZE"}
    sources = {r["file"]: {"blob": revision(repo, f"{head}:{r['file']}"),
                             "sha256": digest(repo / r["file"])} for r in rows}
    return {"schema": SCHEMA, "head": head, "tree": tree, "scope": scope, "epoch": "host",
            "lean": HOST_LEAN, "mathlib": HOST_MATHLIB, "rows": rows, "fixtures": fixtures,
            "source_modules": sources, "root_denominator": len(rows),
            "unit_denominator": len({r['unit_id'] for r in rows if r['unit_id'] is not None}),
            "contract_version": real["contract_version"], "legacy_disposition": real["legacy"]["status"],
            "claim": "RH_OPEN", "c1": "C1_OPEN", "step4": "STEP4_INDEPENDENT_SUPPLIER_OPEN",
            "proof_acceptance": False, "supplier_promotions": 0}


def prepare(args):
    repo, stage, out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    require(not stage.exists() and not out.exists(), "stage/output must be new paths")
    binding = bind_repo(repo, args.scope)
    require(stage != out and stage not in out.parents and out not in stage.parents,
            "stage and evidence directories must be disjoint")
    # Authenticates the sealed integration tree; ancestry-sensitive fixtures are
    # deliberately checked only after source composition and sealing.
    from research.RHRC.integration.documentation_combined.merge_all_scope import validate_descendant
    source_gate = validate_descendant(repo, require_clean=True)
    require(source_gate["checked_commit"] == binding["head"], "source-scope head differs")
    subprocess.run(["git", "-C", str(repo), "worktree", "add", "--detach", str(stage), binding["head"]], check=True)
    exact_epoch(stage)
    require(not (stage / ".lake/build").exists(), "inherited project build directory")
    out.mkdir(parents=True)
    for spec in binding["fixtures"].values():
        dest = stage / spec["stage_path"]
        require(not dest.exists(), "fixture staging would overwrite a path")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((repo / spec["path"]).read_bytes())
    write(out / "inputs.json", binding)
    write(out / "stage-inventory.json", stage_sources(stage))
    write(out / "source-scope.json", source_gate)
    write(out / "receipt.json", {**binding, "status": "PREPARED_SOURCE_ONLY",
                                  "stock": "NOT_RUN", "closure": "NOT_RUN",
                                  "repeat": "NOT_RUN", "alternate": "NOT_RUN"})


class Execution:
    def __init__(self, repo, stage, out, scope):
        require(not os.environ.get("LEAN_PATH"), "inherited LEAN_PATH is not permitted")
        self.repo, self.stage, self.out = repo.resolve(), stage.resolve(), out.resolve()
        self.binding = bind_repo(self.repo, scope)
        require(json.loads((self.out / "inputs.json").read_bytes()) == self.binding, "prepared inputs changed")
        require(revision(self.stage, "HEAD") == self.binding["head"], "stage head differs")
        require(revision(self.stage, "HEAD^{tree}") == self.binding["tree"], "stage tree differs")
        require(not git(self.stage, "diff", "--name-only", "HEAD"), "stage has tracked source/configuration edits")
        require(stage_sources(self.stage) == json.loads((self.out / "stage-inventory.json").read_bytes()),
                "stage source inventory changed")
        exact_epoch(self.stage)
        self.commands = []
        self.env = {**os.environ, "LAKE_ARTIFACT_CACHE": "false", "LEAN_ABORT_ON_PANIC": "1",
                    "LEAN_NUM_THREADS": "2", "PYTHONDONTWRITEBYTECODE": "1"}
        self.objects = self.out / "objects"
        self.source_map = {module(p): p for p in stage_sources(self.stage)}
        self.compiled = {}

    def run(self, label, command, *, env=None, reject=None, timeout=21600, cwd=None):
        path = self.out / (label + ".log")
        require(not path.exists(), "refusing to overwrite log " + label)
        started = datetime.now(timezone.utc).isoformat()
        print("START", label, flush=True)
        try:
            with path.open("wb") as stream:
                p = subprocess.run([str(s) for s in command], cwd=cwd or self.stage,
                                   env=env or self.env, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
            code = p.returncode
        except subprocess.TimeoutExpired:
            code = 124
        record = {"command": [str(s) for s in command], "cwd": str(cwd or self.stage), "started_utc": started,
                  "exit_code": code, "log": path.name, "sha256": digest(path)}
        self.commands.append(record)
        write(self.out / "commands.json", self.commands)
        print("END", label, code, flush=True)
        text = path.read_text(errors="replace")
        if reject is not None:
            negative_result(code, text, reject)
        else:
            require(code == 0, "command failed: " + label + " (" + str(code) + ")")
        return text

    def lean(self, label, source, obj=None, reject=None):
        # Lake supplies only the exact stage/package paths. The controlled fresh
        # project output comes first; prepare rejects inherited project objects.
        command = ["lake", "env", "bash", "-c",
                   'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', "_", str(self.objects),
                   "-DmaxHeartbeats=800000", "--root=" + str(self.stage if Path(source).is_relative_to(self.stage) else Path(source).parent)]
        if obj is not None:
            command += ["-o", str(obj)]
        command += [str(source)]
        return self.run(label, command, reject=reject)

    def compile(self, mod):
        if mod in self.compiled:
            return
        if mod not in self.source_map:
            return  # the pinned dependency object must resolve at elaboration
        path = self.stage / self.source_map[mod]
        require(not mod.startswith("Zeta23Arithmetic"), "arithmetic import in native source cone")
        text = path.read_text()
        for line in text.splitlines():
            m = re.match(r"^\s*(?:public\s+)?import\s+(.+)", line)
            if m:
                words = m.group(1).split("--", 1)[0].split()
                for name in words:
                    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name), "unsupported import syntax")
                    self.compile(name)
        obj = self.objects / (mod.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists(), "project object was not fresh: " + mod)
        self.lean("module-" + mod, path, obj)
        require(obj.is_file(), "successful compiler did not emit object: " + mod)
        self.compiled[mod] = {"source": str(path.relative_to(self.stage)), "source_sha256": digest(path),
                              "object_sha256": digest(obj)}
        write(self.out / "compiled-modules.json", self.compiled)


def dependency_identity(execution, rebuild=False, runtime_receipt=None):
    packages = exact_epoch(execution.stage)
    records = {}
    for p in packages:
        require(p.get("type") == "git" and re.fullmatch(r"[0-9a-f]{40}", p.get("rev", "")),
                "dependency must have an exact Git pin")
        folder = execution.stage / ".lake/packages" / p["name"]
        require(folder.is_dir() and revision(folder, "HEAD") == p["rev"], "dependency source pin differs")
        require(not git(folder, "diff", "--name-only", "HEAD"), "dependency source has tracked edits")
        records[p["name"]] = {"revision": p["rev"], "tree": revision(folder, "HEAD^{tree}"),
                               "path": str(folder.resolve())}
    version = execution.run("lean-version", ["lake", "env", "lean", "--version"])
    require(re.search(r"Lean \(version 4\.33\.0-rc2(?:,|\s|\))", version), "executed compiler epoch differs")
    prefix = execution.run("lean-prefix", ["lake", "env", "lean", "--print-prefix"]).strip()
    binary = Path(prefix) / "bin/lean"
    require(binary.is_file(), "compiler executable missing")
    runtime = "PINNED_VERSION_AND_EXECUTABLE_HASH_ONLY"
    if runtime_receipt is not None:
        from authenticate_runtime import validate
        runtime = validate(runtime_receipt.resolve(), Path(prefix))
        bundled = execution.out / "runtime-authentication"
        bundled.mkdir()
        for name in ("runtime-receipt.json", "runtime-members.jsonl"):
            shutil.copyfile(runtime_receipt.parent / name, bundled / name)
        require(digest(bundled / "runtime-receipt.json") == runtime["receipt_sha256"] and
                digest(bundled / "runtime-members.jsonl") == runtime["members_sha256"],
                "runtime authentication changed while bundling")
    before_build = None
    if rebuild:
        # Opt-in and checked before any build: this never deletes/reuses a
        # shared cache. Use a separate stage whose package outputs are absent.
        require(not (execution.stage / ".lake/packages").is_symlink(), "dependency package directory is a symlink")
        for p in packages:
            directory = execution.stage / ".lake/packages" / p["name"]
            require(not directory.is_symlink() and directory.resolve().is_relative_to(execution.stage.resolve()),
                    "dependency rebuild source is not a private stage directory")
            require_fresh_build(directory / ".lake/build", "dependency " + p["name"])
        require(all(not list((execution.stage / ".lake/packages" / p["name"]).rglob("*.olean*"))
                    for p in packages), "fresh dependency rebuild requires absent dependency objects")
        write(execution.out / "dependency-before-build.json",
              {"schema": "PR333_NATIVE_CLEAN_DEPENDENCY_INPUTS_V1", "packages": records,
               "inherited_object_count": 0})
        before_build = digest(execution.out / "dependency-before-build.json")
        execution.run("dependency-build-from-pinned-sources", ["lake", "build", "Mathlib"])
    require(not git(execution.stage, "diff", "--name-only", "HEAD"), "dependency setup changed host source/configuration")
    objects = object_inventory(execution.stage / ".lake/packages")
    require(bool(objects), "no dependency objects")
    write(execution.out / "dependency-objects.json", objects)
    return {"packages": records, "lean_executable_sha256": digest(binary), "lean_prefix": prefix,
            "lean_version": version.strip(), "package_object_count": len(objects),
            "package_object_inventory_sha256": digest(execution.out / "dependency-objects.json"),
            "before_build_sha256": before_build,
            "object_provenance": "BUILT_FROM_CLEAN_PINNED_SOURCES" if rebuild else "INHERITED_OBJECTS_INVENTORIED_NOT_AUTHENTICATED",
            "runtime_authentication": runtime,
            "execution_context": {**host_identity(),
                                  "runner_name": os.environ.get("RUNNER_NAME"),
                                  "run_id": os.environ.get("GITHUB_RUN_ID"),
                                  "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                                  "job": os.environ.get("GITHUB_JOB")}}


def supplemental_controls(ex):
    fixture = (ex.stage / "S5PCofactorBudgetExpected.lean").read_text()
    implicit = fixture.replace("namespace S5PCofactorBudgetExpected", "namespace NativeImplicitExpected").replace(
        "end S5PCofactorBudgetExpected", "end NativeImplicitExpected")
    require(implicit.count("∀ α X : ℝ") == 2 and implicit.count("∀ α X B : ℝ") == 1,
            "supplemental explicit-binder fixture changed")
    implicit = implicit.replace("∀ α X : ℝ", "∀ {α : ℝ} (X : ℝ)").replace(
        "∀ α X B : ℝ", "∀ {α : ℝ} (X B : ℝ)")
    for i, row in enumerate(ex.binding["rows"]):
        source_module = module(row["file"])
        extra = (f"import {source_module}\nimport S5PCofactorBudgetExpected\n" + BINDERS +
                 f"namespace NativeExtraControl\ndef Expected : Prop := {row['expected']}\n"
                 f"theorem root : True → {row['expected']} := fun _ => @{row['root']}\nend NativeExtraControl\n" +
                 rigid("NativeExtraControl.root", "NativeExtraControl.Expected"))
        path = ex.out / f"supplemental-extra-{i}.lean"
        path.write_text(extra)
        ex.lean(path.stem, path, reject="M27 exact elaborated type mismatch")
        path = ex.out / f"supplemental-implicit-{i}.lean"
        path.write_text(f"import {source_module}\n" + implicit + BINDERS +
                        rigid(row["root"], row["expected"].replace("S5PCofactorBudgetExpected", "NativeImplicitExpected")))
        ex.lean(path.stem, path, reject="NATIVE_BINDER_MISMATCH")


def stock(args):
    ex = Execution(args.repo, args.stage, args.out, args.scope)
    state = {**ex.binding, "status": "RUNNING", "stock": "NOT_RUN", "closure": "NOT_RUN",
             "repeat": "NOT_RUN", "alternate": "NOT_RUN", "proof_acceptance": False}
    write(ex.out / "receipt.json", state)
    try:
        require(not ex.objects.exists(), "fresh project output already exists")
        require_fresh_build(ex.stage / ".lake/build", "project")
        ex.objects.mkdir()
        state["environment"] = dependency_identity(ex, args.rebuild_dependencies, args.runtime_receipt)
        write(ex.out / "receipt.json", state)
        for label, source, failure in negative_probes():
            path = ex.out / ("control-" + label + ".lean")
            path.write_text(source)
            ex.lean("control-" + label, path, reject=failure)
        for spec in ex.binding["fixtures"].values():
            ex.compile(module(spec["stage_path"]))
        for row in ex.binding["rows"]:
            ex.compile(module(row["file"]))
        if args.scope == "cofactor":
            require("Zeta23.Step4Compression.Native.S5Prefix.MertensBound" in ex.compiled,
                    "actual Mertens dependency did not compile freshly")
            supplemental_controls(ex)
        probe = ex.out / "ExactTypes.lean"
        imports = sorted({module(r["file"]) for r in ex.binding["rows"]} |
                         {module(f["stage_path"]) for f in ex.binding["fixtures"].values()})
        source = "import Lean\n" + "".join("import " + m + "\n" for m in imports) + BINDERS
        for row in ex.binding["rows"]:
            source += f"\nexample : {row['expected']} := @{row['root']}\n" + rigid(row["root"], row["expected"])
            source += f"\nset_option pp.universes false in\n#print axioms {row['root']}\n"
        probe.write_text(source)
        text = ex.lean("exact-types", probe, ex.objects / "ExactTypes.olean")
        state["exact_results"] = positive_reports(text, ex.binding["rows"])
        state["stock"] = "PASS_FRESH_PROJECT_EXACT_TYPE_BINDER_AXIOM"
        extractor = VERIFY / "Step4Closure.lean"
        ex.lean("closure-extractor", extractor, ex.objects / "Step4Closure.olean")
        graph = ex.out / "dependency-closure.jsonl"
        pairs = sorted((r["root"], module(r["file"])) for r in ex.binding["rows"])
        closure = ex.out / "Closure.lean"
        closure.write_text("import Step4Closure\n" + "".join("import " + m + "\n" for m in imports) +
            "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n" +
            "  Step4Closure.exportClosure #[\n" + ",\n".join(f"    (`{n}, `{m})" for n,m in pairs) +
            "\n  ] " + json.dumps(str(graph)) + " true\n")
        ex.lean("closure", closure)
        closure_receipt = audit_graph(graph, ex.binding["rows"])
        write(ex.out / "closure.json", {**ex.binding, **closure_receipt,
                                      "extractor_sha256": digest(extractor)})
        state["closure"] = "PASS_COMPLETE_FOUR_CHANNELS"
        state["closure_sha256"] = digest(graph)
        state["objects"] = object_inventory(ex.objects)
        verify_dependency_artifacts(ex.out, state["environment"], ex.commands, ex.stage)
        state["status"] = "PASS_STOCK_EXACT_CLOSURE"
    except Exception:
        state["status"] = "FAILED_OR_BLOCKED"
        state["error"] = traceback.format_exc()
        raise
    finally:
        state["commands_sha256"] = digest(ex.out / "commands.json") if (ex.out / "commands.json").exists() else None
        state["candidate_fixtures_unchanged"] = stage_sources(ex.stage) == json.loads((ex.out / "stage-inventory.json").read_bytes())
        state["candidate_fixtures_unchanged"] = state["candidate_fixtures_unchanged"] and not bool(
            git(ex.stage, "diff", "--name-only", "HEAD"))
        write(ex.out / "receipt.json", state)
    require(state["candidate_fixtures_unchanged"], "source mutated during stock replay")


def alternate(args):
    ex = Execution(args.repo, args.stage, args.out, args.scope)
    state = json.loads((ex.out / "receipt.json").read_bytes())
    require(state["status"] == "PASS_STOCK_EXACT_CLOSURE" and state["closure"] == "PASS_COMPLETE_FOUR_CHANNELS",
            "alternate requires full current stock/closure success")
    require(object_inventory(ex.objects) == state["objects"], "compiled stock proof objects changed")
    require(digest(ex.out / "dependency-closure.jsonl") == state["closure_sha256"], "stock closure changed")
    ex.commands = json.loads((ex.out / "commands.json").read_bytes())
    require(digest(ex.out / "commands.json") == state["commands_sha256"], "stock commands changed")
    verify_dependency_artifacts(ex.out, state["environment"], ex.commands, ex.stage)
    if isinstance(state["environment"]["runtime_authentication"], dict):
        from authenticate_runtime import validate
        require(validate(ex.out / "runtime-authentication/runtime-receipt.json",
                         Path(state["environment"]["lean_prefix"])) == state["environment"]["runtime_authentication"],
                "authenticated runtime changed before alternate")
    checker = args.checker.resolve()
    require(revision(checker, "HEAD") == CHECKER_COMMIT and revision(checker, "HEAD^{tree}") == CHECKER_TREE,
            "alternate checker source identity differs")
    require(not git(checker, "diff", "--name-only", "HEAD"), "checker has tracked source edits")
    require(blob((checker / "Lean4Lean/Replay.lean").read_bytes()) == CHECKER_REPLAY_BLOB,
            "actual replay implementation differs")
    require((checker / "lean-toolchain").read_bytes() == (ex.stage / "lean-toolchain").read_bytes(),
            "checker compiler epoch differs")
    checker_manifest = json.loads((checker / "lake-manifest.json").read_bytes())
    require([(p["name"], p["rev"]) for p in checker_manifest["packages"]] == [("batteries", CHECKER_BATTERIES)],
            "checker Batteries pin differs")
    batteries = checker / ".lake/packages/batteries"
    require(not (checker / ".lake/packages").is_symlink() and not batteries.is_symlink() and
            batteries.resolve().is_relative_to(checker) and batteries.is_dir() and
            revision(batteries, "HEAD") == CHECKER_BATTERIES and
            not git(batteries, "diff", "--name-only", "HEAD"), "checker actual Batteries source differs")
    require_fresh_build(checker / ".lake/build", "checker")
    require_fresh_build(batteries / ".lake/build", "checker Batteries")
    checker_objects = checker / ".lake/build/lib/lean"
    replay_file = ex.out / "Alternate.lean"
    replay_file.write_text(alternate_source(ex.binding["rows"]))
    try:
        prefix = ex.run("checker-runtime-prefix", ["lake", "env", "lean", "--print-prefix"], cwd=checker).strip()
        require(prefix == state["environment"]["lean_prefix"], "checker build runtime differs from proof runtime")
        write(ex.out / "checker-before-build.json",
              {"commit": CHECKER_COMMIT, "tree": CHECKER_TREE, "batteries": CHECKER_BATTERIES,
               "inherited_object_count": 0, "path": str(checker), "lean_prefix": prefix})
        ex.run("checker-build-from-pinned-sources", ["lake", "build", "+Lean4Lean.Replay"], cwd=checker)
        require((checker_objects / "Lean4Lean/Replay.olean").is_file(), "fresh checker build omitted Replay.olean")
        checker_inventory = object_inventory(checker / ".lake")
        write(ex.out / "checker-objects.json", checker_inventory)
        command = ["lake", "env", "bash", "-c",
                   'export LEAN_PATH="$1:$2:$LEAN_PATH"; exec lean --run "$3"', "_",
                   str(ex.objects), str(checker_objects), str(replay_file)]
        text = ex.run("alternate", command)
        counts = alternate_reports(text, ex.binding["rows"])
        require(object_inventory(ex.objects) == state["objects"], "stock objects changed during alternate")
        require(object_inventory(checker / ".lake") == checker_inventory, "checker objects changed during alternate")
        require(revision(checker, "HEAD") == CHECKER_COMMIT and not git(checker, "diff", "--name-only", "HEAD") and
                revision(batteries, "HEAD") == CHECKER_BATTERIES and not git(batteries, "diff", "--name-only", "HEAD"),
                "checker source changed during alternate")
        verify_dependency_artifacts(ex.out, state["environment"], ex.commands, ex.stage)
        state["alternate"] = "PASS_ALL_ROOTS_FRESH_LEAN4LEAN"
        state["alternate_results"] = counts
        state["checker"] = {"commit": CHECKER_COMMIT, "tree": CHECKER_TREE,
                             "objects_manifest_sha256": digest(ex.out / "checker-objects.json"),
                             "before_build_sha256": digest(ex.out / "checker-before-build.json"),
                             "batteries": CHECKER_BATTERIES,
                             "invalid_export_control": "PASS_ACTUAL_REPLAY_REJECTION"}
    except Exception:
        state["alternate"] = "FAILED_OR_BLOCKED"
        state["alternate_error"] = traceback.format_exc()
        raise
    finally:
        state["commands_sha256"] = digest(ex.out / "commands.json")
        write(ex.out / "receipt.json", state)


def require_independent_dependency_executions(first, second):
    different_host = different_hosts(first["execution_context"], second["execution_context"])
    require(bool(first["packages"]) and first["packages"].keys() == second["packages"].keys(),
            "dependency rebuild package identities differ")
    separate_paths = all(first["packages"][name]["path"] != second["packages"][name]["path"]
                         for name in first["packages"])
    require(different_host or separate_paths, "dependency rebuilds share the same host and paths")


def compare(first, second, output, repo=REPO, full=False):
    require(first.resolve() != second.resolve(), "repeat directory equals original")
    records = [json.loads((p / "receipt.json").read_bytes()) for p in (first, second)]
    a,b = records
    binding = bind_repo(repo.resolve(), a["scope"])
    for p,r in zip((first, second), records):
        require(json.loads((p / "inputs.json").read_bytes()) == binding, "repeat source binding differs")
        require(all(r[k] == v for k,v in binding.items()), "repeat receipt differs from source binding")
        require(r["status"] == "PASS_STOCK_EXACT_CLOSURE", "incomplete stock repeat")
        require(positive_reports((p / "exact-types.log").read_text(), binding["rows"]) == r["exact_results"],
                "repeat actual exact-type reports differ")
        audit_graph(p / "dependency-closure.jsonl", binding["rows"])
        if r["alternate"] == "PASS_ALL_ROOTS_FRESH_LEAN4LEAN":
            require((p / "Alternate.lean").read_text() == alternate_source(binding["rows"]), "alternate source differs")
            require(alternate_reports((p / "alternate.log").read_text(), binding["rows"]) == r["alternate_results"],
                    "alternate actual reports differ")
            checker = r["checker"]
            require(checker["commit"] == CHECKER_COMMIT and checker["tree"] == CHECKER_TREE and
                    checker["batteries"] == CHECKER_BATTERIES, "repeat checker identity differs")
            checker_objects = checked_json(p, "checker-objects.json", checker["objects_manifest_sha256"])
            require("build/lib/lean/Lean4Lean/Replay.olean" in checker_objects, "checker Replay object is absent")
            before = checked_json(p, "checker-before-build.json", checker["before_build_sha256"])
            require(before["commit"] == CHECKER_COMMIT and before["tree"] == CHECKER_TREE and
                    before["batteries"] == CHECKER_BATTERIES and before["inherited_object_count"] == 0 and
                    before["lean_prefix"] == r["environment"]["lean_prefix"], "checker clean-build evidence differs")
        require(r["candidate_fixtures_unchanged"] is True, "repeat source mutated")
        require(digest(p / "dependency-closure.jsonl") == r["closure_sha256"], "repeat graph hash differs")
        require(object_inventory(p / "objects") == r["objects"], "repeat objects differ from receipt")
        require(digest(p / "commands.json") == r["commands_sha256"], "repeat command receipt changed")
        commands = json.loads((p / "commands.json").read_bytes())
        for command in commands:
            require(digest(p / command["log"]) == command["sha256"], "repeat log hash differs")
        verify_dependency_artifacts(p, r["environment"], commands)
        if r["alternate"] == "PASS_ALL_ROOTS_FRESH_LEAN4LEAN":
            command = command_succeeded(commands, ["lake", "build", "+Lean4Lean.Replay"])
            require(command["cwd"] == before["path"], "checker build executed in a different checkout")
    for key in ("head", "tree", "scope", "rows", "fixtures", "source_modules", "objects", "closure_sha256", "exact_results"):
        require(a[key] == b[key], "repeat differs: " + key)
    independent = all(r["environment"]["object_provenance"] == "BUILT_FROM_CLEAN_PINNED_SOURCES" for r in records)
    if independent:
        require_independent_dependency_executions(a["environment"], b["environment"])
    result = {"schema": SCHEMA + "_REPEAT", "head": a["head"], "tree": a["tree"], "scope": a["scope"],
              "root_denominator": a["root_denominator"],
              "unit_denominator": a["unit_denominator"], "roots": a["rows"],
              "repeat": "PASS_INDEPENDENT_DEPENDENCY_REBUILD" if independent else "PASS_FRESH_PROJECT_REPEAT_ONLY",
              "alternate": "PASS_BOTH" if all(r["alternate"] == "PASS_ALL_ROOTS_FRESH_LEAN4LEAN" for r in records) else "INCOMPLETE",
              "runtime_authentication": "PASS_BOTH" if all(isinstance(r["environment"]["runtime_authentication"],dict) and r["environment"]["runtime_authentication"].get("status") == "PASS" for r in records) else "REQUIRES_SEPARATE_RELEASE_AUTHENTICATION",
              "input_receipts": [digest(p / "receipt.json") for p in (first, second)],
              "proof_acceptance": False, "supplier_promotions": 0}
    if full:
        require(independent, "full qualification needs two clean pinned dependency rebuilds")
        require(result["alternate"] == "PASS_BOTH", "full qualification needs both alternate root sets")
        require(result["runtime_authentication"] == "PASS_BOTH", "full qualification needs authenticated release runtimes")
        result["qualification"] = "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION"
    else:
        result["qualification"] = "PARTIAL_EVIDENCE_COMPARISON_ONLY"
    require(not output.exists(), "repeat output exists")
    write(output, result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("inventory", "prepare", "stock", "alternate", "compare", "verify"))
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--scope", choices=("mandatory", *MANDATORY_PARTITIONS, "cofactor", "s1-generic",
                                           *RECOVERED_ROOTS), default="mandatory")
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--second", type=Path)
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--rebuild-dependencies", action="store_true")
    parser.add_argument("--runtime-receipt", type=Path)
    args = parser.parse_args()
    if args.mode == "inventory":
        rows, _ = rows_for(args.repo.resolve(), args.scope)
        print(json.dumps({"scope": args.scope, "root_denominator": len(rows), "rows": rows,
                          "proof_acceptance": False}, indent=2))
    elif args.mode in {"compare", "verify"}:
        parser.error("compare requires --out FIRST_DIR --second SECOND_DIR --stage REPORT_JSON") if not all((args.out,args.second,args.stage)) else None
        print(json.dumps(compare(args.out,args.second,args.stage,args.repo,args.mode == "verify"), indent=2))
    else:
        if not args.stage or not args.out:
            parser.error("--stage and --out are required")
        if args.mode == "alternate" and not args.checker:
            parser.error("alternate requires --checker")
        {"prepare": prepare, "stock": stock, "alternate": alternate}[args.mode](args)


if __name__ == "__main__":
    main()

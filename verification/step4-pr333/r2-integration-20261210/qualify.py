#!/usr/bin/env python3
"""Execute source-bound Round 2 supplemental scopes without promoting original units.

Each stock invocation requires a new authenticated compact project stage. Cached
package objects are permitted and explicitly do not establish an independent
dependency rebuild. Stock, complete closure, alternate kernels and retained-byte
repetition are separate gates; no phase accepts RH or an arithmetic supplier.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
VERIFY = HERE.parent
PROJECT = ("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")
COMPILER_SHA256 = "bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38"
ARCHIVE_SHA256 = "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(VERIFY))
sys.path.insert(0, str(VERIFY / "integration-20261209/analytic"))
import generate_probes as probes
import checks
from closure_successor import AXIOMS, CHANNELS, KINDS, STANDARD
from replay_successor import direct_elaboration_args, direct_elaboration_profile, tracked_inventory
from qualify_shared_alternate import PRIMITIVES, check_markers


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, record):
    with Path(path).open("x") as stream:
        json.dump(record, stream, indent=2, sort_keys=True)
        stream.write("\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def module_path(module):
    require(probes.NAME.fullmatch(module) is not None, "invalid module name")
    return Path(module.replace(".", "/") + ".lean")


def imports(text):
    return probes.source_imports(text)


def identity(repo, requested):
    head = git(repo, "rev-parse", requested + "^{commit}").decode().strip()
    require(head == git(repo, "rev-parse", "HEAD").decode().strip(), "requested head is not checkout HEAD")
    require(not git(repo, "status", "--porcelain", "--untracked-files=all").strip(), "source checkout is dirty")
    event_head = os.environ.get("STEP4_SOURCE_SHA")
    require(not event_head or event_head == head, "wrong Actions source head")
    return {"head": head, "tree": git(repo, "rev-parse", head + "^{tree}").decode().strip()}


def registry(repo, scope):
    path = repo / HERE.relative_to(REPO) / "SUPPLEMENTAL_ROOTS.json"
    record = probes.validate_registry(json.loads(path.read_text()), repo)
    require(scope in record["scopes"], "unknown supplemental scope")
    rows = [r for r in record["roots"] if r["scope"] == scope]
    return path, record, rows


def project_order(stage, modules):
    """Resolve every real project import and reject cycles/missing sources."""
    done, visiting, order = set(), set(), []
    def visit(module):
        if module in done:
            return
        require(module not in visiting, "project import cycle: " + module)
        visiting.add(module)
        path = stage / module_path(module)
        require(path.is_file(), "missing project dependency source: " + module)
        for dep in imports(path.read_text()):
            if dep.startswith(PROJECT):
                visit(dep)
        visiting.remove(module)
        done.add(module)
        order.append(module)
    for module in sorted(set(modules)):
        visit(module)
    return order


def validate_runtime(path, compiler, live=True):
    record = json.loads(path.read_text())
    require(record.get("schema") == "S4Q_PINNED_LEAN_RUNTIME_AUTHENTICATION_V1"
            and record.get("status") == "PASS" and record.get("error_count") == 0
            and record.get("expected_archive_sha256") == ARCHIVE_SHA256
            and record.get("actual_archive_sha256") == ARCHIVE_SHA256
            and all(record.get(k) is True for k in ("archive_verified", "selected_inventory_complete",
                "comparisons_complete", "runtime_stable_during_comparison")), "runtime authentication incomplete")
    members = path.with_name("runtime-members.jsonl")
    require(sha(members) == record["member_manifest_sha256"], "runtime manifest changed")
    rows = [json.loads(line) for line in members.read_text().splitlines()]
    require(len(rows) == record["member_manifest_records"] == record["selected_archive_members"]
            == record["selected_installed_members"] and len({r["path"] for r in rows}) == len(rows),
            "runtime member denominator differs")
    require(all(r["status"] == "PASS" and r["archive_sha256"] == r["installed_sha256"]
                for r in rows), "runtime member comparison failed")
    helper_path = VERIFY / "s4q-review-20261209/authenticate_pinned_lean.py"
    require(record["verifier_sha256"] == sha(helper_path), "runtime authenticator source changed")
    require([r["installed_sha256"] for r in rows if r["path"] == "bin/lean"] == [COMPILER_SHA256]
            and compiler["sha256"] == COMPILER_SHA256, "executed compiler differs from authenticated runtime")
    if live:
        root = Path(record["installed_root"]).resolve()
        require(Path(compiler["path"]).resolve() == (root / "bin/lean").resolve(),
                "executed compiler is outside authenticated runtime")
        require(sha(compiler["path"]) == COMPILER_SHA256, "live compiler bytes changed")
        helper = load("r2_runtime_inventory", helper_path)
        require(set(helper.installed_inventory(root)) == {r["path"] for r in rows}, "live runtime inventory changed")
        for row in rows:
            member = root / row["path"]
            require(not Path(row["path"]).is_absolute() and ".." not in Path(row["path"]).parts
                    and member.resolve().is_relative_to(root)
                    and member.resolve().relative_to(root).as_posix() == row["installed_resolved_path"]
                    and ("symlink" if member.is_symlink() else "regular") == row["installed_kind"]
                    and member.stat().st_size == row["installed_bytes"]
                    and sha(member) == row["installed_sha256"], "live runtime member changed: " + row["path"])
    return {"receipt_sha256": sha(path), "members_sha256": sha(members), "status": "PASS"}


def check_command_result(code, text, reject=None, kernel_reject=False):
    if kernel_reject:
        require(code == 1 and "sorryAx" in text and "axiom" in text.lower()
                and "Your solution is okay!" not in text, "invalid export did not reach forbidden-axiom rejection")
    elif reject:
        require(code == 1, "intended Lean rejection must finish with exit 1")
        checks.check_negative(code, text, reject)
    else:
        require(code == 0, "compiler/checker command failed with exit " + str(code))


def validate_stock_command(name, command, text, intended_rejections):
    expected = intended_rejections.get(name)
    require(command["rejection_marker"] == expected and command["kernel_rejection"] is False,
            "command rejection policy differs from authoritative control")
    check_command_result(command["exit_code"], text, expected)


def validate_object_population(mandatory, recorded, actual):
    require(bool(mandatory) and mandatory <= set(recorded) == actual,
            "retained object population differs")


class Commands:
    def __init__(self, stage, out):
        self.stage, self.out = stage, out

    def run(self, tag, argv, reject=None, kernel_reject=False):
        require(not os.environ.get("LEAN_PATH"), "unset inherited LEAN_PATH")
        log = self.out / (tag + ".log")
        print("START", tag, flush=True)
        with log.open("xb") as stream:
            code = subprocess.run([str(x) for x in argv], cwd=self.stage,
                                  stdout=stream, stderr=subprocess.STDOUT).returncode
        save(self.out / (tag + ".command.json"), {"argv": [str(x) for x in argv],
            "cwd": str(self.stage), "exit_code": code, "log": log.name,
            "sha256": sha(log), "rejection_marker": reject, "kernel_rejection": kernel_reject})
        text = log.read_text(errors="replace")
        check_command_result(code, text, reject, kernel_reject)
        print("PASS", tag, flush=True)
        return text


def lean(objects, *args):
    return ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', "_", objects, *args]


def environment(stage, commands):
    require((stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0", "wrong Lean epoch")
    version = commands.run("compiler-version", ["lake", "env", "lean", "--version"]).strip()
    require("4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, "wrong compiler")
    compiler = Path(commands.run("compiler-path", ["lake", "env", "bash", "-c", "command -v lean"]).strip()).resolve()
    require(sha(compiler) == COMPILER_SHA256, "compiler executable hash differs")
    manifest = json.loads((stage / "lake-manifest.json").read_text())
    pins = {}
    for p in manifest["packages"]:
        require(p["type"] == "git" and p["name"] not in pins, "invalid package manifest")
        root = stage / ".lake/packages" / p["name"]
        require(git(root, "rev-parse", "HEAD").decode().strip() == p["rev"]
                and not git(root, "diff", "--name-only", "HEAD").strip(), "dependency source differs: " + p["name"])
        pins[p["name"]] = p["rev"]
    require(pins["mathlib"] == "56a005855ea17e0b0958f73ec801ae140b0a1679", "wrong Mathlib pin")
    return {"compiler": version, "compiler_file": {"path": str(compiler), "sha256": sha(compiler)},
            "packages": pins, "configuration": {p: sha(stage / p) for p in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json")},
            "dependency_objects": "CACHED_PACKAGE_OBJECTS_NOT_INDEPENDENTLY_REBUILT"}


def source_receipt(stage, path, ident):
    record = json.loads(path.read_text())
    require(all(record.get(k) == v for k, v in ident.items()), "stage receipt belongs to a different source")
    if record.get("integration_compatibility"):
        compat = load("r2_compatibility", VERIFY / "integration-20261209/analytic/compatibility/apply.py")
        compat.validate_link(record)
    require(record["sources"] == tracked_inventory(stage), "stage source inventory differs")
    return record


def authenticate_current_step4(repo, head, stage=None):
    """The current Step 4 directories are copied verbatim by s3_direct.prepare.

    Other historical stage modules retain their preparation/overlay provenance;
    this function does not relabel those historical bytes as current HEAD files.
    """
    paths = ("Zeta23/Step4Compression", "Zeta23Arithmetic/Research/Step4Compression")
    result = {}
    for entry in git(repo, "ls-tree", "-r", "-z", head, "--", *paths).split(b"\0"):
        if not entry:
            continue
        header, raw = entry.split(b"\t", 1)
        path = raw.decode()
        if not path.endswith(".lean"):
            continue
        mode, kind, expected = header.decode().split()
        require((mode, kind) == ("100644", "blob"), "unexpected current source mode")
        data = ((stage or repo) / path).read_bytes()
        require(probes.blob(data) == expected, "current Step 4 stage source differs from HEAD: " + path)
        result[path] = hashlib.sha256(data).hexdigest()
    require(result, "empty current Step 4 source inventory")
    return result


def retain_objects(source, destination, module, files):
    stem = module_path(module).with_suffix("")
    matches = sorted((source / stem.parent).glob(stem.name + ".*"))
    matches = [p for p in matches if p.is_file() and p.suffix != ".lean" and
               (".olean" in p.name or p.suffix in {".ilean", ".ir"} or p.name.endswith(".ir.sig"))]
    require(any(p.name == stem.name + ".olean" for p in matches), "candidate/fixture object missing: " + module)
    for p in matches:
        rel = p.relative_to(source)
        target = destination / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, target)
        files[target.as_posix()] = sha(target)


def stock(args):
    repo, stage, out = args.repo, args.stage, args.out
    ident = identity(repo, args.head)
    registry_path, record, rows = registry(repo, args.scope)
    require(not out.exists() and out != stage and stage not in out.parents and repo not in out.parents,
            "fresh external evidence directory required")
    require(not any((stage / ".lake/build").rglob("*.olean*")), "inherited project objects")
    original = source_receipt(stage, args.source_receipt, ident)
    current_step4 = authenticate_current_step4(repo, ident["head"], stage)
    out.mkdir(parents=True)
    commands = Commands(stage, out)
    try:
        env = environment(stage, commands)
        runtime = validate_runtime(args.runtime_receipt, env["compiler_file"])
        shutil.copyfile(args.runtime_receipt, out / "runtime-receipt.json")
        shutil.copyfile(args.runtime_receipt.with_name("runtime-members.jsonl"), out / "runtime-members.jsonl")
        save(out / "stage-source.json", original)
        packet = probes.generate(record, registry_path, repo, out / "packet", [args.scope])
        objects = out / "objects"
        objects.mkdir()
        profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
        selected = packet["compilation_order"]["2_candidate_modules"]
        for module in selected:
            relative = module_path(module).as_posix()
            require((stage / relative).read_bytes() == git(repo, "show", ident["head"] + ":" + relative),
                    "staged candidate differs from committed source: " + relative)
        fixture_modules = packet["compilation_order"]["1_independent_expected_modules"]
        fixture_deps = {dep for module in fixture_modules for dep in
            imports((out / "packet/source" / module_path(module)).read_text()) if dep.startswith(PROJECT)}
        prerequisite_order = project_order(stage, fixture_deps)
        require(set(prerequisite_order).isdisjoint(r["module"] for r in rows),
                "literal expectation imports a candidate in its own scope")
        order = project_order(stage, [*selected, *fixture_deps])
        built = set()
        def build(module):
            if module in built:
                return
            path = module_path(module)
            obj = stage / ".lake/build/lib/lean" / path.with_suffix(".olean")
            require(not obj.exists(), "unaccounted inherited project object: " + module)
            obj.parent.mkdir(parents=True, exist_ok=True)
            commands.run("build-" + module, ["lake", "env", "lean",
                *direct_elaboration_args(path.as_posix(), profile), "-o", obj, path])
            require(obj.is_file(), "compiler produced no project object")
            built.add(module)
        for module in prerequisite_order:
            build(module)
        def compile_packet(module, reject=None):
            path = out / "packet/source" / module_path(module)
            obj = objects / module_path(module).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            return commands.run("packet-" + module, lean(objects,
                *direct_elaboration_args(module_path(module).as_posix(), profile),
                "--root=" + str(out / "packet/source"), "-o", obj, path), reject=reject)
        for module in fixture_modules:
            compile_packet(module)
        for module in order:
            build(module)
        for module in packet["compilation_order"]["3_positive_then_negative_comparator_controls"]:
            item = packet["files"]["source/" + module_path(module).as_posix()]
            log = compile_packet(module, item["required_rejection_marker"])
            if item["expected_exit"] == 0:
                checks.check_stock_log(log, ["R2ProbeControl.actual"])
        consumer = packet["compilation_order"]["4_exact_type_binder_axiom_consumers"][0]
        axioms = checks.check_stock_log(compile_packet(consumer), [r["root"] for r in rows])
        require(original["sources"] == tracked_inventory(stage), "stage changed during compilation")
        require(env["configuration"] == {p: sha(stage / p) for p in env["configuration"]}, "configuration changed")
        require(sha(env["compiler_file"]["path"]) == COMPILER_SHA256, "compiler changed")
        files = {}
        for module in order:
            path = module_path(module)
            dest = out / "project-sources" / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(stage / path, dest)
        for module in selected:
            retain_objects(stage / ".lake/build/lib/lean", out / "candidate-objects", module, files)
        for module in [*fixture_modules, consumer, "R2Probe.ControlPositive"]:
            retain_objects(objects, out / "retained-objects", module, files)
        files = {str(Path(p).relative_to(out)): value for p, value in files.items()}
        save(out / "stock.json", {**ident, "schema": "PR333_R2_STOCK_V1", "scope": args.scope,
            "status": "PASS_STOCK_EXACT_TYPES_BINDERS_AXIOMS_CONTROLS", "repeat": args.repeat,
            "run_id": os.getenv("GITHUB_RUN_ID"), "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"),
            "stage": str(stage), "roots": rows, "project_modules": order, "candidate_modules": selected,
            "current_step4_sha256": current_step4,
            "historical_source_binding": "PRESERVED_COMPACT_PREPARATION_AND_EXPLICIT_OVERLAY_RECEIPTS",
            "environment": env, "runtime": runtime, "registry_sha256": sha(registry_path),
            "driver_sha256": sha(Path(__file__)), "generator_sha256": sha(HERE / "generate_probes.py"),
            "source_receipt_sha256": sha(out / "stage-source.json"), "axioms": axioms,
            "fixture_before_candidate": True, "retained_objects": files,
            "stock_command_sha256": {p.name: sha(p) for p in out.glob("*.command.json")},
            "project_source_sha256": {str(p.relative_to(out)): sha(p) for p in (out / "project-sources").rglob("*.lean")},
            "proof_acceptance": False, "full_qualification": False,
            "independent_dependency_rebuild": "NOT_PERFORMED", "original_unit_discharge": [],
            "claim_status": probes.CLAIMS})
    except Exception as error:
        save(out / "stock-failure.json", {**ident, "scope": args.scope, "status": "FAILED_OR_BLOCKED",
            "error": str(error), "proof_acceptance": False})
        raise


def verify_stock(repo, head, scope, out, stage=None):
    ident = identity(repo, head)
    path, record, rows = registry(repo, scope)
    s = json.loads((out / "stock.json").read_text())
    require(s["schema"] == "PR333_R2_STOCK_V1" and s["scope"] == scope and s["roots"] == rows
            and all(s[k] == v for k, v in ident.items()) and s["proof_acceptance"] is False
            and s["full_qualification"] is False and s["fixture_before_candidate"] is True
            and s["status"] == "PASS_STOCK_EXACT_TYPES_BINDERS_AXIOMS_CONTROLS"
            and s["independent_dependency_rebuild"] == "NOT_PERFORMED"
            and s["original_unit_discharge"] == [] and s["claim_status"] == probes.CLAIMS,
            "stock scope/source/disposition mismatch")
    require(s["registry_sha256"] == sha(path) and s["driver_sha256"] == sha(Path(__file__))
            and s["generator_sha256"] == sha(HERE / "generate_probes.py"), "qualification sources changed")
    build_plan = probes.candidate_build_plan(record, repo, rows)
    require(s["candidate_modules"] == build_plan["ordered_modules"], "candidate build population differs")
    require(s["current_step4_sha256"] == authenticate_current_step4(repo, ident["head"], stage),
            "current Step 4 source binding differs")
    validate_runtime(out / "runtime-receipt.json", s["environment"]["compiler_file"], live=stage is not None)
    require(sha(out / "stage-source.json") == s["source_receipt_sha256"], "stage receipt changed")
    packet = json.loads((out / "packet/probe-source-manifest.json").read_text())
    fixture_paths = {r["fixture"] for r in rows}
    fixtures = [f for f in record["fixtures"] if f["path"] in fixture_paths]
    consumer = "R2Probe.Check" + probes.module_stem(scope)
    controls = probes.control_sources(checks)
    order = {"1_independent_expected_modules": [f["module"] for f in fixtures],
             "2_candidate_modules": build_plan["ordered_modules"],
             "3_positive_then_negative_comparator_controls": ["R2Probe.Control" + suffix for suffix in controls],
             "4_exact_type_binder_axiom_consumers": [consumer]}
    require(packet["root_count"] == len(rows) and packet["registry_sha256"] == sha(path)
            and packet["scopes"] == [scope] and packet["candidate_build_plan"] == build_plan
            and packet["compilation_order"] == order, "probe population/build order mismatch")
    authoritative_sources = {"source/" + module_path(f["module"]).as_posix(): (repo / f["path"]).read_bytes() for f in fixtures}
    authoritative_sources["source/" + module_path(consumer).as_posix()] = probes.consumer(rows, checks).encode()
    authoritative_sources.update({"source/" + module_path("R2Probe.Control" + suffix).as_posix(): content.encode()
                                  for suffix, (content, _) in controls.items()})
    require(set(packet["files"]) == set(authoritative_sources), "probe file population differs")
    for relative, item in packet["files"].items():
        data = probes.source_path(out / "packet", relative).read_bytes()
        require(data == authoritative_sources[relative] and hashlib.sha256(data).hexdigest() == item["sha256"], "probe source changed")
    fixture_deps = {dep for f in fixtures for dep in imports((repo / f["path"]).read_text()) if dep.startswith(PROJECT)}
    project_modules = project_order(out / "project-sources", [*build_plan["ordered_modules"], *fixture_deps])
    require(s["project_modules"] == project_modules and set(s["project_source_sha256"]) ==
            {"project-sources/" + module_path(m).as_posix() for m in project_modules}, "retained project cone differs")
    source_record = json.loads((out / "stage-source.json").read_text())
    require(all(source_record.get(k) == v for k, v in ident.items()), "retained stage head/tree differs")
    staged = source_record["sources"]
    for module in project_modules:
        relative = module_path(module).as_posix()
        require(sha(out / "project-sources" / relative) == s["project_source_sha256"]["project-sources/" + relative]
                == staged[relative], "retained project source differs from authenticated stage")
        if relative in s["current_step4_sha256"]:
            require(staged[relative] == s["current_step4_sha256"][relative], "current proof source changed")
    mandatory_objects = {"candidate-objects/" + module_path(m).with_suffix(".olean").as_posix()
                         for m in build_plan["ordered_modules"]}
    mandatory_objects |= {"retained-objects/" + module_path(m).with_suffix(".olean").as_posix()
                          for m in [*order["1_independent_expected_modules"], consumer, "R2Probe.ControlPositive"]}
    actual_objects = {str(p.relative_to(out)) for folder in ("candidate-objects", "retained-objects")
                      for p in (out / folder).rglob("*") if p.is_file()}
    validate_object_population(mandatory_objects, s["retained_objects"], actual_objects)
    for relative, expected in s["retained_objects"].items():
        require(sha(probes.source_path(out, relative)) == expected, "retained object changed")
    expected_commands = {"packet-" + m + ".command.json" for group in
        ("1_independent_expected_modules", "3_positive_then_negative_comparator_controls",
         "4_exact_type_binder_axiom_consumers") for m in order[group]}
    expected_commands |= {"build-" + m + ".command.json" for m in project_modules}
    expected_commands |= {"compiler-version.command.json", "compiler-path.command.json"}
    require(expected_commands == set(s["stock_command_sha256"]), "required stock commands missing or extra")
    intended_rejections = {"packet-R2Probe.Control" + suffix + ".command.json": diagnostic
                           for suffix, (_, diagnostic) in controls.items()}
    for name, digest in s["stock_command_sha256"].items():
        p = probes.source_path(out, name)
        require(sha(p) == digest, "stock command record changed")
        c = json.loads(p.read_text())
        log = probes.source_path(out, c["log"])
        require(sha(log) == c["sha256"], "command log changed")
        validate_stock_command(name, c, log.read_text(), intended_rejections)
    checks.check_stock_log((out / "packet-R2Probe.ControlPositive.log").read_text(), ["R2ProbeControl.actual"])
    consumer = packet["compilation_order"]["4_exact_type_binder_axiom_consumers"][0]
    require(checks.check_stock_log((out / ("packet-" + consumer + ".log")).read_text(),
            [r["root"] for r in rows]) == s["axioms"], "axiom receipt differs")
    if stage is not None:
        require(str(stage) == s["stage"], "wrong live stage")
        source_receipt(stage, out / "stage-source.json", ident)
        require(s["environment"]["configuration"] == {p: sha(stage / p) for p in s["environment"]["configuration"]},
                "live configuration changed")
        for name, revision in s["environment"]["packages"].items():
            package = stage / ".lake/packages" / name
            require(git(package, "rev-parse", "HEAD").decode().strip() == revision
                    and not git(package, "diff", "--name-only", "HEAD").strip(), "live dependency source changed")
        for path, digest in s["retained_objects"].items():
            if path.startswith("candidate-objects/"):
                live = stage / ".lake/build/lib/lean" / path.removeprefix("candidate-objects/")
            else:
                live = out / "objects" / path.removeprefix("retained-objects/")
            require(sha(live) == digest, "live candidate/fixture object changed")
    return s, record, rows


def audit_graph(graph, roots, allowed_modules, scope, policy=None):
    """Full four-channel graph with finite project origins and scope restrictions."""
    policy = policy or {}
    forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
    if scope.startswith(("s1-", "s2-", "gwin-")):
        forbidden |= checks.FORBIDDEN
    forbidden |= set(policy.get("forbidden_exact_additions", []))
    nodes, edges = {}, dict.fromkeys(CHANNELS, 0)
    with graph.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "schema" in row:
                require(row == {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(nodes),
                    "roots": [list(pair) for pair in roots]} and not stream.read(1), "closure footer mismatch")
                break
            require(set(row) == {"name", "module", "kind", *CHANNELS}, "unexpected closure fields")
            name, origin, kind = row["name"], row["module"], row["kind"]
            require(name and name not in nodes and name not in forbidden, "duplicate/forbidden declaration: " + name)
            require(kind in KINDS and (kind != "AXIOM" or name in AXIOMS), "forbidden declaration kind/axiom")
            require(origin in allowed_modules or origin.split(".", 1)[0] in STANDARD, "unregistered source origin")
            require(not origin.startswith("Zeta23.RHReference."), "archived endpoint dependency")
            require(not any(origin.startswith(pattern[:-1]) if pattern.endswith("*") else origin == pattern
                            for pattern in policy.get("forbidden_origins", [])), "forbidden scope origin")
            for channel in CHANNELS:
                refs = row[channel]
                require(isinstance(refs, list) and all(isinstance(n, str) and n for n in refs)
                        and refs == sorted(set(refs)), "invalid dependency channel")
                edges[channel] += len(refs)
            deps = set().union(*(row[c] for c in CHANNELS[:3]))
            require(set(row["instance_refs"]) <= deps, "unaccounted instance dependency")
            nodes[name] = (origin, kind, deps)
        else:
            raise ValueError("missing closure footer")
    union, counts = set(), {}
    for root, origin in roots:
        require(root in nodes and nodes[root][:2] == (origin, "THEOREM"), "wrong root origin/kind")
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            require(name in nodes, "open dependency edge")
            reached.add(name)
            pending.extend(nodes[name][2] - reached)
        union |= reached
        counts[root] = len(reached)
    require(len(union) == len(nodes), "unrequested closure nodes")
    require(set(policy.get("required_actual_inputs", [])) <= union, "missing required actual proof inputs")
    return {"sha256": sha(graph), "declarations": len(nodes), "roots": counts, "edges": edges,
            "allowed_project_modules": sorted(allowed_modules), "forbidden": sorted(forbidden),
            "required_actual_inputs": sorted(policy.get("required_actual_inputs", []))}


def closure(args):
    s, record, rows = verify_stock(args.repo, args.head, args.scope, args.out, args.stage)
    out, objects = args.out, args.out / "objects"
    commands = Commands(args.stage, out)
    exporter = VERIFY / "Step4Closure.lean"
    commands.run("closure-exporter", lean(objects, "--root=" + str(VERIFY), "-o", objects / "Step4Closure.olean", exporter))
    roots = [(r["root"], r["module"]) for r in rows]
    graph, driver = out / "closure.jsonl", out / "Closure.lean"
    driver.write_text("import Step4Closure\n" + "".join("import " + m + "\n" for m in sorted({m for _, m in roots}))
        + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
        + "  Step4Closure.exportClosure #[\n" + ",\n".join(f"    (`{r}, `{m})" for r, m in roots)
        + "\n  ] " + json.dumps(str(graph)) + "\n")
    commands.run("closure-export", lean(objects, "--tstack=400000", driver))
    result = audit_graph(graph, roots, s["project_modules"], args.scope,
                         record["scopes"][args.scope].get("additional_dependency_policy"))
    verify_stock(args.repo, args.head, args.scope, out, args.stage)
    save(out / "closure.json", {"schema": "PR333_R2_CLOSURE_V1", "head": s["head"], "tree": s["tree"],
        "scope": args.scope, "stock_sha256": sha(out / "stock.json"), "exporter_sha256": sha(exporter),
        **result, "proof_acceptance": False})


def verify_closure(repo, head, scope, out, stage=None):
    s, registry_record, rows = verify_stock(repo, head, scope, out, stage)
    c = json.loads((out / "closure.json").read_text())
    actual = audit_graph(out / "closure.jsonl", [(r["root"], r["module"]) for r in rows],
        s["project_modules"], scope, registry_record["scopes"][scope].get("additional_dependency_policy"))
    require(c["schema"] == "PR333_R2_CLOSURE_V1" and c["head"] == s["head"] and c["tree"] == s["tree"]
            and c["scope"] == scope and c["stock_sha256"] == sha(out / "stock.json")
            and c["exporter_sha256"] == sha(VERIFY / "Step4Closure.lean")
            and all(c[k] == v for k, v in actual.items()), "closure receipt differs")
    return s, registry_record, rows


def alternate_wrapper(rows, solution):
    names = {r["fixture_module"] for r in rows}
    if solution:
        names |= {r["module"] for r in rows}
    return "".join("import " + m + "\n" for m in sorted(names)) + "\n".join(
        f"theorem r2_check_{i} : {r['expected']} := " + ("@" + r["root"] if solution else "by sorry")
        for i, r in enumerate(rows)) + "\n"


def alternate_config(rows, invalid=False):
    return {"challenge_module": "R2AlternateChallenge",
            "solution_module": "R2AlternateInvalid" if invalid else "R2AlternateSolution",
            "theorem_names": ["r2_check_" + str(i) for i in range(len(rows))],
            "permitted_axioms": sorted(AXIOMS), "enable_nanoda": True}


def alternate(args):
    s, _, rows = verify_closure(args.repo, args.head, args.scope, args.out, args.stage)
    out, objects = args.out, args.out / "objects"
    commands = Commands(args.stage, out)
    os.environ["COMPARATOR_BWRAP"] = "/usr/bin/bwrap"
    commands.run("alternate-preflight", ["bash", args.repo / "verification/opica-native-terminal/checker-preflight.sh",
                                        out / "checker-preflight"])
    require((out / "checker-preflight/checker-preflight-pass.txt").read_text().strip() ==
            "NATIVE_CHECKER_PREFLIGHT_PASS", "missing real alternate-checker preflight")
    aliases = ["r2_check_" + str(i) for i in range(len(rows))]
    config = alternate_config(rows)
    save(out / "comparator.json", config)
    exports = {}
    with tempfile.TemporaryDirectory(prefix="r2-kernel-", dir=args.stage.parent) as temp:
        work = Path(temp)
        for module, solution in (("R2AlternateChallenge", False), ("R2AlternateSolution", True), ("R2AlternateInvalid", False)):
            path = objects / (module + ".lean")
            # The challenge/invalid wrappers are external comparator fixtures,
            # never project candidates. Their sorry exports must be rejected as solutions.
            path.write_text(alternate_wrapper(rows, solution))
            commands.run(module + "-build", lean(objects, "-j1", "--root=" + str(objects), "-o", path.with_suffix(".olean"), path))
            target, log = work / (module + ".ndjson"), out / (module + "-export.log")
            argv = ["lake", "env", "bash", "-c", 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"',
                    "_", str(objects), module, "--", *aliases, *PRIMITIVES]
            with target.open("xb") as stream, log.open("xb") as errors:
                code = subprocess.run(argv, cwd=args.stage, stdout=stream, stderr=errors).returncode
            require(code == 0 and target.stat().st_size > 0, "alternate proof export failed")
            archive = out / (module + ".ndjson.gz")
            with target.open("rb") as source, gzip.open(archive, "wb") as compressed:
                shutil.copyfileobj(source, compressed)
            exports[module] = {"source_sha256": sha(path), "object_sha256": sha(path.with_suffix(".olean")),
                "export_sha256": sha(target), "archive_sha256": sha(archive), "export_exit_code": code,
                "export_log_sha256": sha(log), "argv": argv}
        log = commands.run("independent-kernels", ["lake", "comparator", "--config", out / "comparator.json",
            "--challenge-from-export=" + str(work / "R2AlternateChallenge.ndjson"),
            "--solution-from-export=" + str(work / "R2AlternateSolution.ndjson")])
        check_markers(log)
        save(out / "comparator-invalid.json", alternate_config(rows, invalid=True))
        commands.run("invalid-export-rejection", ["lake", "comparator", "--config", out / "comparator-invalid.json",
            "--challenge-from-export=" + str(work / "R2AlternateChallenge.ndjson"),
            "--solution-from-export=" + str(work / "R2AlternateInvalid.ndjson")], kernel_reject=True)
    verify_closure(args.repo, args.head, args.scope, out, args.stage)
    save(out / "alternate.json", {"schema": "PR333_R2_ALTERNATE_V1", "head": s["head"], "tree": s["tree"],
        "scope": args.scope, "stock_sha256": sha(out / "stock.json"), "closure_sha256": sha(out / "closure.json"),
        "exports": exports, "nanoda": "PASS", "default_kernel": "PASS", "invalid_export_control": "PASS",
        "preflight": "PASS", "proof_acceptance": False, "full_qualification": False})


def verify_alternate(out, stock_record):
    record = json.loads((out / "alternate.json").read_text())
    require(record["schema"] == "PR333_R2_ALTERNATE_V1" and all(record[k] == stock_record[k] for k in ("head", "tree", "scope"))
            and record["stock_sha256"] == sha(out / "stock.json") and record["closure_sha256"] == sha(out / "closure.json")
            and all(record[k] == "PASS" for k in ("nanoda", "default_kernel", "preflight", "invalid_export_control")),
            "alternate evidence incomplete")
    check_markers((out / "independent-kernels.log").read_text())
    require((out / "checker-preflight/checker-preflight-pass.txt").read_text().strip() ==
            "NATIVE_CHECKER_PREFLIGHT_PASS", "missing retained sandbox preflight")
    require(json.loads((out / "comparator.json").read_text()) == alternate_config(stock_record["roots"])
            and json.loads((out / "comparator-invalid.json").read_text()) == alternate_config(stock_record["roots"], invalid=True),
            "alternate configuration changed")
    for tag in ("alternate-preflight", "independent-kernels", "invalid-export-rejection"):
        command = json.loads((out / (tag + ".command.json")).read_text())
        text = (out / command["log"]).read_text()
        require(sha(out / command["log"]) == command["sha256"], "alternate log changed")
        check_command_result(command["exit_code"], text, kernel_reject=tag == "invalid-export-rejection")
    require(set(record["exports"]) == {"R2AlternateChallenge", "R2AlternateSolution", "R2AlternateInvalid"}, "export population differs")
    for module, item in record["exports"].items():
        archive = out / (module + ".ndjson.gz")
        require(sha(archive) == item["archive_sha256"] and sha(out / "objects" / (module + ".lean")) == item["source_sha256"]
                and sha(out / "objects" / (module + ".olean")) == item["object_sha256"], "alternate input changed")
        require((out / "objects" / (module + ".lean")).read_text() ==
                alternate_wrapper(stock_record["roots"], module == "R2AlternateSolution"), "alternate wrapper differs from exact roots")
        command = json.loads((out / (module + "-build.command.json")).read_text())
        require(command["exit_code"] == 0 and sha(out / command["log"]) == command["sha256"]
                and item["export_exit_code"] == 0 and sha(out / (module + "-export.log")) == item["export_log_sha256"],
                "alternate build/export evidence changed")
        with gzip.open(archive, "rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == item["export_sha256"], "alternate export changed")
    return record


def compare_records(a, b):
    require(a["repeat"] == "a" and b["repeat"] == "b", "two distinct named repeats required")
    for field in ("head", "tree", "scope", "roots", "candidate_modules", "project_modules",
                  "registry_sha256", "driver_sha256", "generator_sha256", "retained_objects", "project_source_sha256", "axioms"):
        require(a[field] == b[field], "repeat differs: " + field)
    for field in ("compiler", "packages", "configuration", "dependency_objects"):
        require(a["environment"][field] == b["environment"][field], "repeat environment differs: " + field)
    require(a["environment"]["compiler_file"]["sha256"] == b["environment"]["compiler_file"]["sha256"], "repeat compiler differs")


def compare(args):
    require(args.first != args.second, "repeat artifact directories must differ")
    a, _, _ = verify_closure(args.repo, args.head, args.scope, args.first)
    b, _, _ = verify_closure(args.repo, args.head, args.scope, args.second)
    compare_records(a, b)
    require(sha(args.first / "closure.jsonl") == sha(args.second / "closure.jsonl"), "closure repeat differs")
    alternate_status = "NOT_REQUIRED_BY_STOCK_REPEAT"
    if args.require_alternate:
        for directory, record in ((args.first, a), (args.second, b)):
            verify_alternate(directory, record)
        alternate_status = "PASS_BOTH_REPEATS"
    args.out.parent.mkdir(parents=True, exist_ok=True)
    save(args.out, {"schema": "PR333_R2_REPEAT_V1", "head": a["head"], "tree": a["tree"], "scope": args.scope,
        "status": "PASS_RETAINED_STOCK_CLOSURE_REPEAT", "objects": len(a["retained_objects"]),
        "closure_sha256": sha(args.first / "closure.jsonl"), "alternate": alternate_status,
        "independent_dependency_rebuild": "NOT_PERFORMED", "full_qualification": False,
        "proof_acceptance": False, "original_unit_discharge": [], "claim_status": probes.CLAIMS})


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=("stock", "closure", "alternate", "compare"))
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--head", required=True)
    p.add_argument("--scope", choices=sorted(probes.SCOPE_COUNTS), required=True)
    p.add_argument("--stage", type=Path)
    p.add_argument("--source-receipt", type=Path)
    p.add_argument("--runtime-receipt", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--repeat", choices=("a", "b"))
    p.add_argument("--first", type=Path)
    p.add_argument("--second", type=Path)
    p.add_argument("--require-alternate", action="store_true")
    a = p.parse_args(argv)
    for key in ("repo", "stage", "source_receipt", "runtime_receipt", "out", "first", "second"):
        if getattr(a, key) is not None:
            setattr(a, key, getattr(a, key).resolve())
    require(a.repo == REPO, "run the driver from its own authenticated repository")
    if a.phase == "stock":
        require(a.stage and a.source_receipt and a.runtime_receipt and a.repeat, "stock inputs missing")
    elif a.phase in ("closure", "alternate"):
        require(a.stage is not None, "stage required")
    else:
        require(a.first and a.second, "two retained artifact directories required")
    globals()[a.phase](a)


if __name__ == "__main__":
    main()

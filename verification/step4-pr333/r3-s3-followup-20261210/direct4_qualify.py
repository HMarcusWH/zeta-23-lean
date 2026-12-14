#!/usr/bin/env python3
"""Run the original direct four-root S3 chain with fixture-first comparison.

Consumes the unchanged compact preparation/source/runtime gates. Stock,
four-channel closure/narrow policy/RH endpoint cut, and receipt verification
are executable phases. Independent repeat/rebuild/alternate gates remain
separate; no phase alone admits an arithmetic supplier or an RH claim.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import narrow_s3_policy as narrow

S3 = "Zeta23Arithmetic.Research.Step4Compression.S3."
VERIFY_REL = "verification/step4-pr333/"
REPLAY_HELPER = VERIFY_REL + "replay_successor.py"
REPLAY_HELPER_REVIEW = "940b401df536d043f72e344081a5e367f2e09b4e"
REPLAY_HELPER_REVIEW_SHA256 = "85695f5eba72226b11b1ac6fb6af2ff5334a09ccb9277eb1cf0577ac390d33e4"
M22_REPLAY_REVIEW = "a532b26ab866acb7b32b97c3fb4e4dcc2c60c522"
M22_REPLAY_SHA256 = "5f4c1b1b335f8358fd12d98e8460b8de105b1e408fa925610840a677d813ff61"
INTAKE_REVIEW = "92184219d5cf5c6bf3aeff638456cdf4fea6329f"
INTAKE_SHA256 = "b09c4897378f6356e8f013f273baa78919b3a9b4e6833a2754580536b82715ab"
SCOPE = "s3-original-direct4"
CONSUMER = "R3DirectProbe.Check"
AUDIT_CORE = "Zeta23.OPICANativeTerminal.AuditCore"
ROW_FIXTURE = "R3DirectExpected.RowPositive"
COMPLETION_FIXTURE = "R3DirectExpected.Completion"
ROOT_SELECTION = [
    ("S3.09", S3 + "data_rowdim_pos_independent", S3 + "IndependentSupplier", ROW_FIXTURE, "R2S3Expected.RowPositive"),
    ("S3.11::direct-enough", S3 + "enough_forms_via_projected_coverage_direct", S3 + "IndependentSupplier", COMPLETION_FIXTURE,
     "Step4PR333Expected.S3DirectCompletion.Enough"),
    ("S3.12::direct-enough", S3 + "exists_family_covolumeSq_le_via_projected_coverage_direct", S3 + "IndependentSupplier", COMPLETION_FIXTURE,
     "Step4PR333Expected.S3DirectCompletion.Family"),
    ("I333.S3.T::direct-enough", S3 + "riemannHypothesis_s3_projected_coverage_direct", S3 + "Terminal", COMPLETION_FIXTURE,
     "Step4PR333Expected.S3DirectCompletion.Terminal"),
]
FIXTURES = [
    {"module": ROW_FIXTURE, "path": VERIFY_REL + "r2-s3-20261209/expected/RowPositiveExpected.lean",
     "source_commit": narrow.BASE, "sha256": "6b4d5b9582f6fb16208f3a1ab4c2ad3a7010dc2ac3c48748e7b9e55b2777aafd",
     "provenance": "EXISTING_RETROSPECTIVE_LITERAL_EXPECTATION; not a new pre-candidate freeze"},
    {"module": COMPLETION_FIXTURE, "path": VERIFY_REL + "expected/S3DirectCompletionExpected.lean",
     "source_commit": "2a2fefd7b0aa678ae66842423dddef92f5ccf104",
     "sha256": "75226a3f80d28291b79c475eac5a9de5ed4a22e8511d7b787fdee35c76383924",
     "provenance": "UNCHANGED_ORIGINAL_INDEPENDENT_LITERAL_COMPLETION_FREEZE"},
]


def require(ok, message):
    narrow.require(ok, "S3_DIRECT4: " + message)


def save(path, record):
    narrow.save_new(path, record)


def authenticate_replay_helper(repo):
    # Authenticate the frozen helper or an exact reviewed successor before import.
    path = repo / REPLAY_HELPER
    require(path.is_file() and not path.is_symlink(), "missing regular replay helper")
    data = path.read_bytes()

    def git(*args):
        return narrow.git(repo, "--no-replace-objects", *args)

    require(data == git("show", "HEAD:" + REPLAY_HELPER), "replay helper differs from committed source")
    if data == git("show", narrow.BASE + ":" + REPLAY_HELPER):
        return
    # Authenticate this extension back through the M22 and M50 helper
    # reviews. A hash match alone cannot authorize an unrelated history.
    m22_source = "HEAD"
    if narrow.sha_bytes(data) == INTAKE_SHA256:
        require(data == git("show", INTAKE_REVIEW + ":" + REPLAY_HELPER)
                and git("merge-base", INTAKE_REVIEW, "HEAD").decode().strip() == INTAKE_REVIEW,
                "replay helper lacks its reviewed intake ancestry")
        m22_source = INTAKE_REVIEW + "^"
        data = git("show", m22_source + ":" + REPLAY_HELPER)
        require(narrow.sha_bytes(data) == M22_REPLAY_SHA256,
                "intake repair requires its reviewed M22 predecessor")
    m50_source = "HEAD"
    if narrow.sha_bytes(data) == M22_REPLAY_SHA256:
        require(data == git("show", M22_REPLAY_REVIEW + ":" + REPLAY_HELPER)
                and git("merge-base", M22_REPLAY_REVIEW, m22_source).decode().strip() == M22_REPLAY_REVIEW,
                "replay helper lacks its reviewed M22 ancestry")
        # The M22 budget change must start from the exact M50 transport revision.
        m50_source = M22_REPLAY_REVIEW + "^"
        data = git("show", m50_source + ":" + REPLAY_HELPER)
    require(narrow.sha_bytes(data) == REPLAY_HELPER_REVIEW_SHA256,
            "replay helper is outside the reviewed M50 transition")
    require(data == git("show", REPLAY_HELPER_REVIEW + ":" + REPLAY_HELPER)
            and git("merge-base", REPLAY_HELPER_REVIEW, m50_source).decode().strip() == REPLAY_HELPER_REVIEW,
            "replay helper lacks its reviewed M50 ancestry")


def load_tools(repo):
    authenticate_replay_helper(repo)
    q = narrow.load_existing_gate(repo)
    old_path = repo / (VERIFY_REL + "s3_direct.py")
    require(old_path.read_bytes() == q.git(repo, "show", narrow.BASE + ":" + VERIFY_REL + "s3_direct.py"),
            "existing direct driver changed")
    old = q.load("s3_direct4_unchanged_original_driver", old_path)
    paths = [Path(q.__file__), Path(q.probes.__file__), Path(q.checks.__file__),
             repo / narrow.CLOSURE_REL, old_path]
    for path in paths:
        relative = path.resolve().relative_to(repo.resolve()).as_posix()
        require(path.read_bytes() == q.git(repo, "show", narrow.BASE + ":" + relative),
                "unchanged helper source differs: " + relative)
    identities = {p.resolve().relative_to(repo.resolve()).as_posix(): narrow.sha(p)
                  for p in [*paths, repo / REPLAY_HELPER]}
    identities.update({"adapter": narrow.sha(HERE / "narrow_s3_policy.py"), "driver": narrow.sha(Path(__file__))})
    return q, old, identities


def root_rows(policy):
    profiles = {p["id"]: p for p in policy["per_root"]}
    rows = []
    for uid, root, module, fixture, expected in ROOT_SELECTION:
        require(profiles[uid]["root"] == root and policy["origin_bindings"][root]["module"] == module,
                "original root selection differs from immutable narrow policy")
        rows.append({"unit_id": uid, "root": root, "module": module,
                     "fixture_module": fixture, "expected": expected})
    return rows


def authenticate_fixtures(q, repo, head):
    records, contents = [], {}
    for fixture in FIXTURES:
        path, commit = fixture["path"], fixture["source_commit"]
        q.git(repo, "merge-base", "--is-ancestor", commit, head)
        data = q.git(repo, "show", commit + ":" + path)
        require(narrow.sha_bytes(data) == fixture["sha256"], "literal fixture differs from frozen bytes: " + path)
        require(data == q.git(repo, "show", head + ":" + path) == (repo / path).read_bytes(),
                "current literal fixture differs from frozen source: " + path)
        records.append({**fixture, "blob": q.git(repo, "rev-parse", commit + ":" + path).decode().strip(), "bytes": len(data)})
        contents[fixture["module"]] = data
    target = "Zeta23Arithmetic/Research/Step4Compression/S3/DirectFamilyTarget.lean"
    require(q.git(repo, "show", FIXTURES[1]["source_commit"] + ":" + target)
            == q.git(repo, "show", head + ":" + target) == (repo / target).read_bytes(),
            "frozen direct-family target changed")
    return records, contents


def packet_sources(q, rows, fixture_contents):
    sources = dict(fixture_contents)
    controls = q.probes.control_sources(q.checks)
    rejections = {}
    for suffix, (content, diagnostic) in controls.items():
        module = "R3DirectProbe.Control" + suffix
        sources[module] = content.encode()
        rejections[module] = diagnostic
    sources[CONSUMER] = q.probes.consumer(rows, q.checks).encode()
    return sources, rejections


def build_plan(q, stage, sources, rows):
    fixtures = [f["module"] for f in FIXTURES]
    candidate_modules = sorted({row["module"] for row in rows})
    fixture_deps = {dep for module in fixtures for dep in q.imports(sources[module].decode()) if dep.startswith(q.PROJECT)}
    prerequisites = q.project_order(stage, fixture_deps)
    require(set(prerequisites).isdisjoint(candidate_modules), "literal fixture imports a candidate module")
    order = q.project_order(stage, [*candidate_modules, AUDIT_CORE, *fixture_deps])
    controls = [module for module in sources if module.startswith("R3DirectProbe.Control")]
    phases = [("build-" + m, "project", m) for m in prerequisites]
    phases += [("packet-" + m, "packet", m) for m in fixtures]
    phases += [("build-" + m, "project", m) for m in order if m not in set(prerequisites)]
    phases += [("packet-" + m, "packet", m) for m in controls]
    phases += [("packet-" + CONSUMER, "packet", CONSUMER)]
    return {"fixture_modules": fixtures, "candidate_modules": candidate_modules, "support_modules": [AUDIT_CORE],
            "fixture_dependency_roots": sorted(fixture_deps), "fixture_prerequisites": prerequisites,
            "project_modules": order, "phases": [list(item) for item in phases]}


def compile_command(q, stage, out, item, profile):
    _, kind, module = item
    relative = q.module_path(module)
    if kind == "project":
        obj = stage / ".lake/build/lib/lean" / relative.with_suffix(".olean")
        return ["lake", "env", "lean", *q.direct_elaboration_args(relative.as_posix(), profile), "-o", obj, relative], obj
    source = out / "packet/source" / relative
    obj = out / "objects" / relative.with_suffix(".olean")
    return q.lean(out / "objects", *q.direct_elaboration_args(relative.as_posix(), profile),
                  "--root=" + str(out / "packet/source"), "-o", obj, source), obj


def write_packet(q, out, sources):
    for module, data in sources.items():
        path = out / "packet/source" / q.module_path(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)


def authoritative_context(repo, head, stage):
    q, old, helpers = load_tools(repo)
    ident = q.identity(repo, head)
    policy = narrow.read_policy()
    rows = root_rows(policy)
    fixtures, contents = authenticate_fixtures(q, repo, head)
    sources, rejections = packet_sources(q, rows, contents)
    plan = build_plan(q, stage, sources, rows)
    source_auth = narrow.authenticate_policy_sources(repo, head, policy, HERE / "SOURCE_REVISIONS.json")
    return q, old, {**ident, "scope": SCOPE, "roots": rows, "fixtures": fixtures, "plan": plan,
                   "helper_sha256": helpers, "source_authentication": source_auth}, sources, rejections


def verify_command(q, out, tag, digest, argv, reject=None):
    path = out / (tag + ".command.json")
    require(narrow.sha(path) == digest, "command record changed: " + tag)
    command = narrow.read_json(path)
    require(command["argv"] == [str(x) for x in argv], "command argv differs: " + tag)
    require(command["log"] == tag + ".log", "command log identity differs: " + tag)
    require(command["rejection_marker"] == reject and command["kernel_rejection"] is False,
            "command rejection rule differs: " + tag)
    log = out / command["log"]
    require(narrow.sha(log) == command["sha256"], "command log changed: " + tag)
    q.check_command_result(command["exit_code"], log.read_text(errors="replace"), reject)
    return command, log.read_text(errors="replace")


def project_object_inventory(q, stage, modules):
    """Pin every freshly built project object, without copying the whole cone."""
    root = stage / ".lake/build/lib/lean"
    result = {}
    for module in modules:
        stem = q.module_path(module).with_suffix("")
        require((root / stem).with_suffix(".olean").is_file(), "missing project object: " + module)
        for path in sorted((root / stem.parent).glob(stem.name + ".*")):
            if path.is_file() and (".olean" in path.name or path.suffix in {".ilean", ".ir"} or path.name.endswith(".ir.sig")):
                result[path.relative_to(root).as_posix()] = narrow.sha(path)
    return result


def stock(args):
    repo, stage, out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    q, old, context, sources, rejections = authoritative_context(repo, args.head, stage)
    require(not out.exists() and out != stage and stage not in out.parents and repo not in out.parents,
            "fresh external evidence directory required")
    require(not any((stage / ".lake/build").rglob("*.olean*")), "inherited project objects")
    source_receipt = q.source_receipt(stage, args.source_receipt, {k: context[k] for k in ("head", "tree")})
    current = q.authenticate_current_step4(repo, args.head, stage)
    out.mkdir(parents=True)
    commands = q.Commands(stage, out)
    try:
        environment = q.environment(stage, commands)
        runtime = q.validate_runtime(args.runtime_receipt, environment["compiler_file"])
        shutil.copyfile(args.runtime_receipt, out / "runtime-receipt.json")
        shutil.copyfile(args.runtime_receipt.with_name("runtime-members.jsonl"), out / "runtime-members.jsonl")
        save(out / "stage-source.json", source_receipt)
        save(out / "context.json", context)
        write_packet(q, out, sources)
        (out / "objects").mkdir()
        profile = q.direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
        sequence = ["compiler-version", "compiler-path"]
        axioms = None
        for item in context["plan"]["phases"]:
            tag, kind, module = item
            argv, obj = compile_command(q, stage, out, item, profile)
            require(not obj.exists(), "unaccounted inherited object: " + module)
            obj.parent.mkdir(parents=True, exist_ok=True)
            reject = rejections.get(module) if kind == "packet" else None
            text = commands.run(tag, argv, reject=reject)
            sequence.append(tag)
            if reject is None:
                require(obj.is_file(), "compiler produced no object: " + module)
            if module == "R3DirectProbe.ControlPositive":
                q.checks.check_stock_log(text, ["R2ProbeControl.actual"])
            if module == CONSUMER:
                axioms = q.checks.check_stock_log(text, [r["root"] for r in context["roots"]])
        require(axioms is not None, "no actual four-root type/binder/universe/axiom comparison")
        require(source_receipt["sources"] == q.tracked_inventory(stage), "stage source changed during compilation")
        require(environment["configuration"] == {p: narrow.sha(stage / p) for p in environment["configuration"]},
                "configuration changed during compilation")
        require(narrow.sha(environment["compiler_file"]["path"]) == q.COMPILER_SHA256, "compiler changed")
        retained = {}
        for module in context["plan"]["project_modules"]:
            path = q.module_path(module)
            target = out / "project-sources" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(stage / path, target)
        for module in context["plan"]["candidate_modules"] + [AUDIT_CORE]:
            q.retain_objects(stage / ".lake/build/lib/lean", out / "candidate-objects", module, retained)
        for module in context["plan"]["fixture_modules"] + [CONSUMER, "R3DirectProbe.ControlPositive"]:
            q.retain_objects(out / "objects", out / "retained-objects", module, retained)
        record = {**{k: context[k] for k in ("head", "tree", "scope")}, "schema": "S3_DIRECT4_STOCK_V1",
            "status": "PASS_FIXTURE_FIRST_EXACT_TYPES_BINDERS_UNIVERSES_AXIOMS_CONTROLS", "stage": str(stage),
            "context_sha256": narrow.sha(out / "context.json"), "environment": environment, "runtime": runtime,
            "source_receipt_sha256": narrow.sha(out / "stage-source.json"), "current_step4_sha256": current,
            "packet_sources_sha256": {m: narrow.sha_bytes(b) for m, b in sources.items()}, "axioms": axioms,
            "command_sequence": sequence, "commands": {tag: narrow.sha(out / (tag + ".command.json")) for tag in sequence},
            "retained_objects": {str(Path(p).relative_to(out)): value for p, value in retained.items()},
            "project_object_sha256": project_object_inventory(q, stage, context["plan"]["project_modules"]),
            "project_source_sha256": {m: narrow.sha(out / "project-sources" / q.module_path(m)) for m in context["plan"]["project_modules"]},
            "fixture_before_candidate": True, "independent_dependency_rebuild": "NOT_PERFORMED",
            "proof_acceptance": False, "full_qualification": False, "independent_supplier_admitted": False,
            "original_unit_discharge": []}
        save(out / "direct4-stock.json", record)
        verify_stock(repo, args.head, stage, out)
    except Exception as error:
        save(out / "direct4-stock-failure.json", {"schema": "S3_DIRECT4_FAILURE_V1", "head": args.head,
             "phase": "stock", "error": str(error), "proof_acceptance": False})
        raise


def verify_stock(repo, head, stage, out):
    q, old, context, sources, rejections = authoritative_context(repo, head, stage)
    stock = narrow.read_json(out / "direct4-stock.json")
    require(stock["schema"] == "S3_DIRECT4_STOCK_V1" and stock["status"] == "PASS_FIXTURE_FIRST_EXACT_TYPES_BINDERS_UNIVERSES_AXIOMS_CONTROLS"
            and stock["head"] == head and stock["tree"] == context["tree"] and stock["scope"] == SCOPE
            and stock["stage"] == str(stage) and stock["fixture_before_candidate"] is True
            and stock["proof_acceptance"] is False and stock["full_qualification"] is False
            and stock["independent_supplier_admitted"] is False and stock["original_unit_discharge"] == []
            and stock["independent_dependency_rebuild"] == "NOT_PERFORMED", "stock source/scope/disposition differs")
    require(narrow.sha(out / "context.json") == stock["context_sha256"] and narrow.read_json(out / "context.json") == context,
            "immutable root/fixture/plan/source context differs")
    require(stock["current_step4_sha256"] == q.authenticate_current_step4(repo, head, stage), "current Step4 bytes differ")
    require(narrow.sha(out / "stage-source.json") == stock["source_receipt_sha256"], "preparation receipt changed")
    source_receipt = q.source_receipt(stage, out / "stage-source.json", {k: context[k] for k in ("head", "tree")})
    runtime = q.validate_runtime(out / "runtime-receipt.json", stock["environment"]["compiler_file"])
    require(runtime == stock["runtime"], "runtime authentication differs")
    require(stock["environment"]["configuration"] == {p: narrow.sha(stage / p) for p in stock["environment"]["configuration"]},
            "live compact configuration changed")
    require((stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
            and "4.35.0" in stock["environment"]["compiler"]
            and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in stock["environment"]["compiler"],
            "compact compiler epoch differs")
    manifest = narrow.read_json(stage / "lake-manifest.json")
    packages = manifest["packages"]
    require(all(p["type"] == "git" for p in packages)
            and len({p["name"] for p in packages}) == len(packages)
            and {p["name"]: p["rev"] for p in packages} == stock["environment"]["packages"],
            "complete package revision population differs")
    for name, revision in stock["environment"]["packages"].items():
        package = stage / ".lake/packages" / name
        require(q.git(package, "rev-parse", "HEAD").decode().strip() == revision
                and not q.git(package, "diff", "--name-only", "HEAD").strip(), "live package source changed: " + name)
    require(stock["environment"]["packages"]["mathlib"] == "56a005855ea17e0b0958f73ec801ae140b0a1679", "wrong Mathlib pin")
    require(stock["packet_sources_sha256"] == {m: narrow.sha_bytes(b) for m, b in sources.items()}, "packet source population differs")
    actual_packet = {p.relative_to(out / "packet/source").as_posix() for p in (out / "packet/source").rglob("*.lean")}
    require(actual_packet == {q.module_path(m).as_posix() for m in sources}, "packet files missing or added")
    for module, content in sources.items():
        require((out / "packet/source" / q.module_path(module)).read_bytes() == content, "packet source changed: " + module)
    expected_order = ["compiler-version", "compiler-path"] + [item[0] for item in context["plan"]["phases"]]
    require(stock["command_sequence"] == expected_order and set(stock["commands"]) == set(expected_order),
            "fixture-first command sequence differs")
    profile = q.direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    environments = {"compiler-version": ["lake", "env", "lean", "--version"],
                    "compiler-path": ["lake", "env", "bash", "-c", "command -v lean"]}
    for tag, argv in environments.items():
        command, text = verify_command(q, out, tag, stock["commands"][tag], argv)
        require(command["cwd"] == str(stage), "environment command used wrong stage")
        if tag == "compiler-version":
            require(text.strip() == stock["environment"]["compiler"], "compiler version result differs")
        else:
            require(Path(text.strip()).resolve() == Path(stock["environment"]["compiler_file"]["path"]).resolve(),
                    "compiler path result differs")
    for item in context["plan"]["phases"]:
        tag, kind, module = item
        argv, _ = compile_command(q, stage, out, item, profile)
        command, text = verify_command(q, out, tag, stock["commands"][tag], argv, rejections.get(module) if kind == "packet" else None)
        require(command["cwd"] == str(stage), "compile command used wrong stage")
        if module == "R3DirectProbe.ControlPositive":
            q.checks.check_stock_log(text, ["R2ProbeControl.actual"])
        if module == CONSUMER:
            require(q.checks.check_stock_log(text, [r["root"] for r in context["roots"]]) == stock["axioms"], "axiom report differs")
    required_objects = {"candidate-objects/" + q.module_path(m).with_suffix(".olean").as_posix()
                        for m in context["plan"]["candidate_modules"] + [AUDIT_CORE]}
    required_objects |= {"retained-objects/" + q.module_path(m).with_suffix(".olean").as_posix()
                         for m in context["plan"]["fixture_modules"] + [CONSUMER, "R3DirectProbe.ControlPositive"]}
    objects = {str(p.relative_to(out)) for folder in ("candidate-objects", "retained-objects") for p in (out / folder).rglob("*") if p.is_file()}
    q.validate_object_population(required_objects, stock["retained_objects"], objects)
    for relative, digest in stock["retained_objects"].items():
        live = (stage / ".lake/build/lib/lean" / relative.removeprefix("candidate-objects/")) if relative.startswith("candidate-objects/") else (out / "objects" / relative.removeprefix("retained-objects/"))
        require(narrow.sha(out / relative) == narrow.sha(live) == digest, "live/retained object changed: " + relative)
    require(project_object_inventory(q, stage, context["plan"]["project_modules"]) == stock["project_object_sha256"],
            "fresh project dependency object population/bytes changed")
    require(set(stock["project_source_sha256"]) == set(context["plan"]["project_modules"]), "project source cone differs")
    require(q.project_order(out / "project-sources", [*context["plan"]["candidate_modules"], AUDIT_CORE,
            *context["plan"]["fixture_dependency_roots"]]) == context["plan"]["project_modules"], "retained source import cone differs")
    for module, digest in stock["project_source_sha256"].items():
        relative = q.module_path(module)
        require(narrow.sha(out / "project-sources" / relative) == narrow.sha(stage / relative)
                == source_receipt["sources"][relative.as_posix()] == digest, "retained/live project source changed: " + module)
    return q, old, stock, context


def endpoint_cut_source(old):
    """Extract precisely the original guard literal, without executing old closure."""
    tree = ast.parse(Path(old.__file__).read_text())
    closure = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "closure")
    choices = [n.args[0] for n in ast.walk(closure) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
               and isinstance(n.func.value, ast.Name) and n.func.value.id == "guard" and n.func.attr == "write_text"]
    require(len(choices) == 1 and isinstance(choices[0], ast.JoinedStr), "original endpoint guard literal changed")
    pieces = []
    for part in choices[0].values:
        if isinstance(part, ast.Constant) and isinstance(part.value, str):
            pieces.append(part.value)
        else:
            require(isinstance(part, ast.FormattedValue) and isinstance(part.value, ast.Name)
                    and part.value.id in {"S3", "TERMINAL"} and part.conversion == -1 and part.format_spec is None,
                    "unexpected expression in original endpoint guard")
            pieces.append(getattr(old, part.value.id))
    return "".join(pieces)


def closure_source(q, rows, graph):
    roots = [(row["root"], row["module"]) for row in rows]
    return ("import Step4Closure\n" + "".join("import " + m + "\n" for m in sorted({m for _, m in roots}))
        + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
        + "  Step4Closure.exportClosure #[\n" + ",\n".join(f"    (`{r}, `{m})" for r, m in roots)
        + "\n  ] " + json.dumps(str(graph)) + "\n")


def closure(args):
    repo, stage, out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    q, old, stock, context = verify_stock(repo, args.head, stage, out)
    commands = q.Commands(stage, out)
    objects = out / "objects"
    exporter = repo / (VERIFY_REL + "Step4Closure.lean")
    require(exporter.read_bytes() == q.git(repo, "show", narrow.BASE + ":" + VERIFY_REL + "Step4Closure.lean"), "existing exporter changed")
    guard, driver, graph = out / "Direct4EndpointCut.lean", out / "Direct4Closure.lean", out / "direct4-closure.jsonl"
    for path, content in [(guard, endpoint_cut_source(old)), (driver, closure_source(q, context["roots"], graph))]:
        with path.open("x") as stream:
            stream.write(content)
    endpoint = commands.run("direct4-rh-endpoint-cut", q.lean(objects, "--tstack=400000", guard))
    require(endpoint.count("S3_RH_ENDPOINT_CUT_PASS") == 1, "original unconditional RH endpoint cut incomplete")
    commands.run("direct4-exporter-build", q.lean(objects, "--root=" + str(exporter.parent), "-o", objects / "Step4Closure.olean", exporter))
    commands.run("direct4-four-channel-export", q.lean(objects, "--tstack=400000", driver))
    result = narrow.audit_narrow_graph(q, graph, [(r["root"], r["module"]) for r in context["roots"]],
        context["plan"]["project_modules"], SCOPE, narrow.read_policy(), context["source_authentication"])
    verify_stock(repo, args.head, stage, out)
    tags = ["direct4-rh-endpoint-cut", "direct4-exporter-build", "direct4-four-channel-export"]
    record = {"schema": "S3_DIRECT4_CLOSURE_V1", "status": "PASS_AUTHENTICATED_FOUR_CHANNEL_NARROW_AND_RH_ENDPOINT_CUT",
        "head": args.head, "tree": context["tree"], "scope": SCOPE,
        "stock_sha256": narrow.sha(out / "direct4-stock.json"), "context_sha256": narrow.sha(out / "context.json"),
        "exporter_sha256": narrow.sha(exporter), "exporter_object_sha256": narrow.sha(objects / "Step4Closure.olean"),
        "endpoint_source_sha256": narrow.sha(guard), "export_driver_sha256": narrow.sha(driver),
        "commands": {tag: narrow.sha(out / (tag + ".command.json")) for tag in tags},
        "narrow_policy": result, "proof_acceptance": False, "full_qualification": False,
        "independent_supplier_admitted": False, "original_unit_discharge": []}
    save(out / "direct4-closure.json", record)
    verify_closure(repo, args.head, stage, out)


def verify_closure(repo, head, stage, out):
    q, old, stock, context = verify_stock(repo, head, stage, out)
    record = narrow.read_json(out / "direct4-closure.json")
    require(record["schema"] == "S3_DIRECT4_CLOSURE_V1"
            and record["status"] == "PASS_AUTHENTICATED_FOUR_CHANNEL_NARROW_AND_RH_ENDPOINT_CUT"
            and record["head"] == head and record["tree"] == context["tree"] and record["scope"] == SCOPE
            and record["proof_acceptance"] is False and record["full_qualification"] is False
            and record["independent_supplier_admitted"] is False and record["original_unit_discharge"] == [],
            "closure source/scope/disposition differs")
    require(record["stock_sha256"] == narrow.sha(out / "direct4-stock.json")
            and record["context_sha256"] == narrow.sha(out / "context.json"), "closure prerequisite receipt changed")
    objects = out / "objects"
    exporter = repo / (VERIFY_REL + "Step4Closure.lean")
    guard, driver, graph = out / "Direct4EndpointCut.lean", out / "Direct4Closure.lean", out / "direct4-closure.jsonl"
    require(exporter.read_bytes() == q.git(repo, "show", narrow.BASE + ":" + VERIFY_REL + "Step4Closure.lean")
            and record["exporter_sha256"] == narrow.sha(exporter)
            and record["exporter_object_sha256"] == narrow.sha(objects / "Step4Closure.olean"), "exporter source/object changed")
    require(guard.read_text() == endpoint_cut_source(old) and narrow.sha(guard) == record["endpoint_source_sha256"], "dedicated RH endpoint source changed")
    require(driver.read_text() == closure_source(q, context["roots"], graph) and narrow.sha(driver) == record["export_driver_sha256"], "export root/source population changed")
    command_plan = {
        "direct4-rh-endpoint-cut": q.lean(objects, "--tstack=400000", guard),
        "direct4-exporter-build": q.lean(objects, "--root=" + str(exporter.parent), "-o", objects / "Step4Closure.olean", exporter),
        "direct4-four-channel-export": q.lean(objects, "--tstack=400000", driver)}
    require(set(record["commands"]) == set(command_plan), "closure command population changed")
    for tag, argv in command_plan.items():
        command, text = verify_command(q, out, tag, record["commands"][tag], argv)
        require(command["cwd"] == str(stage), "closure command used wrong stage")
        if tag == "direct4-rh-endpoint-cut":
            require(text.count("S3_RH_ENDPOINT_CUT_PASS") == 1, "original RH endpoint cut marker missing")
    result = narrow.audit_narrow_graph(q, graph, [(r["root"], r["module"]) for r in context["roots"]],
        context["plan"]["project_modules"], SCOPE, narrow.read_policy(), context["source_authentication"])
    require(record["narrow_policy"] == result, "per-root graph/origin policy receipt differs")
    return record


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("plan", "stock", "closure", "verify"))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--head", required=True)
    parser.add_argument("--stage", required=True, type=Path, help="existing authenticated compact stage; fresh project objects for stock")
    parser.add_argument("--out", required=True, type=Path, help="fresh external output for plan/stock; existing output for closure/verify")
    parser.add_argument("--source-receipt", type=Path, help="existing unchanged compact preparation/source receipt, required for stock")
    parser.add_argument("--runtime-receipt", type=Path, help="existing full pinned runtime authentication, required for stock")
    args = parser.parse_args(argv)
    args.repo, args.stage, args.out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    if args.phase == "plan":
        q, old, context, sources, _ = authoritative_context(args.repo, args.head, args.stage)
        require(not args.out.exists(), "fresh plan output required")
        args.out.mkdir(parents=True)
        write_packet(q, args.out, sources)
        save(args.out / "source-plan.json", {**context, "status": "SOURCE_PLAN_ONLY_NOT_EXECUTED", "proof_acceptance": False})
        print("SOURCE_PLAN_ONLY_NOT_EXECUTED")
    elif args.phase == "stock":
        require(args.source_receipt is not None and args.runtime_receipt is not None,
                "stock requires --source-receipt and --runtime-receipt")
        stock(args)
        print("PASS_FIXTURE_FIRST_EXACT_TYPES_BINDERS_UNIVERSES_AXIOMS_CONTROLS")
    elif args.phase == "closure":
        closure(args)
        print("PASS_AUTHENTICATED_FOUR_CHANNEL_NARROW_AND_RH_ENDPOINT_CUT")
    else:
        verify_closure(args.repo, args.head, args.stage, args.out)
        print("PASS_REVERIFIED_DIRECT4_STOCK_AND_CLOSURE_GATES")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)

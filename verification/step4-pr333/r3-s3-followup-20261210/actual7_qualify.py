#!/usr/bin/env python3
"""Qualify seven actual-rank/physical roots after verified same-head direct4.

Only two new candidate modules are built. Their unchanged literal fixtures
are compiled first. The real direct4 stock/closure verifier authenticates
every reused dependency; this driver accepts no caller-supplied graph receipt.
Fresh kernels, alternate kernels and independent rebuilding are separate gates.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

SCOPE = "s3-actual-physical7"
CONSUMER = "R3RankPhysicalProbe.Check"
STOCK_FILE = "actual7-stock.json"
CLOSURE_FILE = "actual7-closure.json"
GRAPH_FILE = "actual7-closure.jsonl"
TOOLING = "verification/step4-pr333/r3-s3-followup-20261210/"
MAPPING_FILE = "RankPhysicalRoots.json"
MAPPING_SHA256 = "ab2ab35fdd73c8b26db6d4ca9d3b6e00149e0b7057bb5c918c0b0bb9b59f11a2"
MAPPING_RECORD_SHA256 = "65ccba48fb6e6dc191b7ea361d2f4d5bae145d9517db2c5b5430f563b389f191"
DIRECT_REVISIONS = {
    "be91813df24bc0fca4dd8c3bb78e1427d1ff0037f1ebc8c00a82627ceb90b499": "e4b330cd680d56ee4f7e4e719eec96a18c70f956",
    "29325502eff40a9b2d5f9078a15ca17d3100de6ea2d7c26c22ba3be20e23ad60": "95ce9fd77b902fa0ad53393f87acb36ee4a7547c",
    "54dea61c405d88e2c24bed57d11c26acea2f96be1aa3d7812969524effea82e1": "bc4ec62371deb217349ba5e956f78557e8cf88d7",
    "a4748c5358202eb27f3f086141b69ff75fba3305b9148d70b2ea8af0055aa57d": "a10c4c7da56781dac570005c34cd68e4671dfaf9",
}
CHANNELS = ("type_refs", "value_refs", "structural_refs", "instance_refs")


def require(ok, message):
    if not ok:
        raise ValueError("S3_ACTUAL7: " + message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique_object)


def save(path, record):
    with Path(path).open("x") as stream:
        json.dump(record, stream, sort_keys=True, indent=2)
        stream.write("\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def load_tools(repo):
    relative = TOOLING + "direct4_qualify.py"
    path = repo / relative
    require(path.is_file() and not path.is_symlink(), "missing regular direct4 verifier")
    data = path.read_bytes()
    revision = DIRECT_REVISIONS.get(sha_bytes(data))
    require(revision is not None, "unreviewed direct4 verifier bytes")
    require(data == git(repo, "--no-replace-objects", "show", "HEAD:" + relative)
            == git(repo, "--no-replace-objects", "show", revision + ":" + relative),
            "direct4 verifier differs from exact committed source")
    require(git(repo, "--no-replace-objects", "merge-base", revision, "HEAD").decode().strip() == revision,
            "direct4 verifier revision is not an ancestor")
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location("r3_actual7_original_direct4", path)
    direct = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(direct)
    q, _, _ = direct.load_tools(repo)
    require(tuple(q.CHANNELS) == CHANNELS, "existing graph vocabulary changed")
    return q, direct


def require_mapping_identity(mapping):
    canonical = json.dumps(mapping, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    require(sha_bytes(canonical) == MAPPING_RECORD_SHA256, "decoded scope/policy changed")


def load_mapping(repo):
    path = repo / (TOOLING + MAPPING_FILE)
    require(sha(path) == MAPPING_SHA256, "supplemental scope/policy bytes changed")
    mapping = read(path)
    require_mapping_identity(mapping)
    require(mapping["scope"] == SCOPE and mapping["consumer_module"] == CONSUMER
            and len(mapping["roots"]) == 7 and len(mapping["fixtures"]) == 2
            and len(mapping["candidate_modules"]) == 2, "wrong supplemental population")
    return mapping


def authenticate_fixtures(q, repo, head, mapping):
    records, contents = [], {}
    for fixture in mapping["fixtures"]:
        commit, path = fixture["source_commit"], fixture["path"]
        q.git(repo, "merge-base", "--is-ancestor", commit, head)
        data = q.git(repo, "show", commit + ":" + path)
        require(sha_bytes(data) == fixture["sha256"] and data ==
                q.git(repo, "show", head + ":" + path) == (repo / path).read_bytes(),
                "literal fixture differs from frozen commit: " + path)
        candidate_path = q.module_path(fixture["candidate_module"]).as_posix()
        require(not q.git(repo, "ls-tree", "-r", commit, "--", candidate_path).strip(),
                "candidate already present at its fixture freeze")
        records.append({**fixture, "blob": q.git(repo, "rev-parse", commit + ":" + path).decode().strip(),
                        "bytes": len(data)})
        contents[fixture["module"]] = data
    return records, contents


def packet_sources(q, mapping, fixture_contents):
    sources, rejections = dict(fixture_contents), {}
    for suffix, (content, diagnostic) in q.probes.control_sources(q.checks).items():
        module = mapping["control_module_prefix"] + suffix
        sources[module], rejections[module] = content.encode(), diagnostic
    sources[CONSUMER] = q.probes.consumer(mapping["roots"], q.checks).encode()
    return sources, rejections


def build_plan(q, stage, mapping, sources, donor_context):
    candidates = mapping["candidate_modules"]
    donor = set(donor_context["plan"]["project_modules"])
    require(set(candidates).isdisjoint(donor), "candidate was already built by direct4 before these fixtures")
    fixture_modules = [f["module"] for f in mapping["fixtures"]]
    fixture_deps = {dep for m in fixture_modules for dep in q.imports(sources[m].decode())
                    if dep.startswith(q.PROJECT)}
    fixture_prerequisites = q.project_order(stage, fixture_deps)
    require(set(fixture_prerequisites).isdisjoint(candidates), "literal fixture imports a candidate")
    packet_deps = {dep for data in sources.values() for dep in q.imports(data.decode())
                   if dep.startswith(q.PROJECT)}
    order = q.project_order(stage, [*candidates, *packet_deps])
    require([m for m in order if m in candidates] == candidates, "candidate dependency order differs")
    reused = [m for m in order if m not in candidates]
    require(set(reused) <= donor, "unverified prerequisite objects: " + ", ".join(sorted(set(reused) - donor)))
    phases = [("packet-" + m, "packet", m) for m in fixture_modules]
    phases += [("build-" + m, "project", m) for m in candidates]
    phases += [("packet-" + m, "packet", m) for m in sources if m.startswith(mapping["control_module_prefix"])]
    phases += [("packet-" + CONSUMER, "packet", CONSUMER)]
    return {"fixture_modules": fixture_modules, "candidate_modules": candidates,
            "fixture_prerequisites": fixture_prerequisites, "project_modules": order,
            "reused_project_modules": reused, "phases": [list(p) for p in phases]}


def authoritative_context(repo, head, stage, direct_out):
    q, direct = load_tools(repo)
    # This executes the full existing stock/source/object/command/closure/narrow
    # and unconditional-endpoint verifier. A JSON graph assertion is insufficient.
    direct.verify_closure(repo, head, stage, direct_out)
    donor_stock, donor_context = read(direct_out / "direct4-stock.json"), read(direct_out / "context.json")
    require(donor_stock["head"] == head and donor_stock["stage"] == str(stage), "direct4 is not same-head/same-stage")
    mapping = load_mapping(repo)
    fixtures, contents = authenticate_fixtures(q, repo, head, mapping)
    sources, rejections = packet_sources(q, mapping, contents)
    plan = build_plan(q, stage, mapping, sources, donor_context)
    identities = {}
    for item in mapping["candidate_sources"]:
        data = q.git(repo, "show", head + ":" + item["path"])
        require(sha_bytes(data) == item["sha256"] and data == (repo / item["path"]).read_bytes()
                == (stage / item["path"]).read_bytes(), "candidate source identity changed: " + item["module"])
        identities[item["module"]] = {**item, "blob": q.git(repo, "rev-parse", head + ":" + item["path"]).decode().strip()}
    driver = Path(__file__).resolve()
    driver_rel = driver.relative_to(repo.resolve()).as_posix()
    require(driver_rel == TOOLING + "actual7_qualify.py" and driver.read_bytes() ==
            q.git(repo, "show", head + ":" + driver_rel), "driver is not the committed same-head source")
    prerequisite = {"out": str(direct_out), "stock_sha256": sha(direct_out / "direct4-stock.json"),
                    "closure_sha256": sha(direct_out / "direct4-closure.json"),
                    "context_sha256": sha(direct_out / "context.json"),
                    "stage_source_sha256": sha(direct_out / "stage-source.json"),
                    "runtime_receipt_sha256": sha(direct_out / "runtime-receipt.json"),
                    "runtime_members_sha256": sha(direct_out / "runtime-members.jsonl")}
    context = {"head": head, "tree": donor_context["tree"], "scope": SCOPE,
               "roots": mapping["roots"], "fixtures": fixtures, "plan": plan,
               "candidate_sources": identities, "mapping_sha256": MAPPING_SHA256,
              "driver_sha256": sha(driver), "direct_driver_sha256": sha(Path(direct.__file__)),
               "direct_prerequisite": prerequisite}
    return q, direct, context, sources, rejections, donor_stock, mapping


def disposition():
    return {"proof_acceptance": False, "full_qualification": False,
            "independent_supplier_admitted": False, "original_unit_discharge": [],
            "independent_dependency_rebuild": "NOT_PERFORMED"}


def stock(args):
    repo, stage, out, direct_out = args.repo, args.stage, args.out, args.direct_out
    q, direct, context, sources, rejections, donor_stock, mapping = authoritative_context(repo, args.head, stage, direct_out)
    require(not out.exists() and out != stage and stage not in out.parents and repo not in out.parents
            and out != direct_out and direct_out not in out.parents, "fresh external evidence directory required")
    for module in context["plan"]["candidate_modules"]:
        stem = stage / ".lake/build/lib/lean" / q.module_path(module).with_suffix("")
        require(not any(stem.parent.glob(stem.name + ".*")), "inherited candidate artifacts: " + module)
    out.mkdir(parents=True)
    commands = q.Commands(stage, out)
    try:
        environment = q.environment(stage, commands)
        require(environment == donor_stock["environment"], "live execution environment differs from direct4")
        for name in ("stage-source.json", "runtime-receipt.json", "runtime-members.jsonl"):
            shutil.copyfile(direct_out / name, out / name)
        save(out / "context.json", context)
        direct.write_packet(q, out, sources)
        (out / "objects").mkdir()
        profile = q.direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
        sequence, axioms = ["compiler-version", "compiler-path"], None
        for item in context["plan"]["phases"]:
            tag, kind, module = item
            argv, obj = direct.compile_command(q, stage, out, item, profile)
            require(not obj.exists(), "unaccounted inherited object: " + module)
            obj.parent.mkdir(parents=True, exist_ok=True)
            reject = rejections.get(module) if kind == "packet" else None
            text = commands.run(tag, argv, reject=reject)
            sequence.append(tag)
            if reject is None:
                require(obj.is_file(), "compiler produced no object: " + module)
            if module == mapping["control_module_prefix"] + "Positive":
                q.checks.check_stock_log(text, ["R2ProbeControl.actual"])
            if module == CONSUMER:
                axioms = q.checks.check_stock_log(text, [r["root"] for r in context["roots"]])
        require(axioms is not None, "seven-root exact comparison was not executed")
        _, _, final_context, _, _, _, _ = authoritative_context(repo, args.head, stage, direct_out)
        require(final_context == context, "source/prerequisite context changed during compilation")
        retained = {}
        for module in context["plan"]["candidate_modules"]:
            q.retain_objects(stage / ".lake/build/lib/lean", out / "candidate-objects", module, retained)
            relative = q.module_path(module)
            target = out / "project-sources" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(stage / relative, target)
        for module in context["plan"]["fixture_modules"] + [CONSUMER, mapping["control_module_prefix"] + "Positive"]:
            q.retain_objects(out / "objects", out / "retained-objects", module, retained)
        record = {"schema": "S3_ACTUAL7_STOCK_V1", "status": "PASS_FIXTURE_FIRST_SEVEN_EXACT_TYPES_BINDERS_UNIVERSES_AXIOMS_CONTROLS",
                  "head": args.head, "tree": context["tree"], "scope": SCOPE, "stage": str(stage),
                  "direct_prerequisite": context["direct_prerequisite"], "context_sha256": sha(out / "context.json"),
                  "environment": environment, "runtime": donor_stock["runtime"],
                  "source_receipt_sha256": sha(out / "stage-source.json"), "current_step4_sha256": donor_stock["current_step4_sha256"],
                  "packet_sources_sha256": {m: sha_bytes(data) for m, data in sources.items()}, "axioms": axioms,
                  "command_sequence": sequence, "commands": {t: sha(out / (t + ".command.json")) for t in sequence},
                  "retained_objects": {str(Path(p).relative_to(out)): value for p, value in retained.items()},
                  "project_object_sha256": direct.project_object_inventory(q, stage, context["plan"]["candidate_modules"]),
                  "project_source_sha256": {m: sha(out / "project-sources" / q.module_path(m)) for m in context["plan"]["candidate_modules"]},
                  "fixture_before_candidate": True, "fresh_candidate_modules": context["plan"]["candidate_modules"],
                  "reused_project_modules": context["plan"]["reused_project_modules"], **disposition()}
        save(out / STOCK_FILE, record)
        verify_stock(repo, args.head, stage, out)
    except Exception as error:
        save(out / "actual7-stock-failure.json", {"schema": "S3_ACTUAL7_FAILURE_V1", "head": args.head,
             "phase": "stock", "error": str(error), **disposition()})
        raise


def verify_stock(repo, head, stage, out):
    stock = read(out / STOCK_FILE)
    direct_out = Path(stock["direct_prerequisite"]["out"])
    q, direct, context, sources, rejections, donor_stock, mapping = authoritative_context(repo, head, stage, direct_out)
    require(stock["schema"] == "S3_ACTUAL7_STOCK_V1"
            and stock["status"] == "PASS_FIXTURE_FIRST_SEVEN_EXACT_TYPES_BINDERS_UNIVERSES_AXIOMS_CONTROLS"
            and stock["head"] == head and stock["tree"] == context["tree"] and stock["scope"] == SCOPE
            and stock["stage"] == str(stage) and stock["fixture_before_candidate"] is True
            and all(stock[k] == v for k, v in disposition().items()), "stock source/scope/disposition differs")
    require(stock["direct_prerequisite"] == context["direct_prerequisite"]
            and sha(out / "context.json") == stock["context_sha256"] and read(out / "context.json") == context,
            "same-head direct prerequisite or exact seven-root context differs")
    for name in ("stage-source.json", "runtime-receipt.json", "runtime-members.jsonl"):
        require(sha(out / name) == sha(direct_out / name), "copied prerequisite receipt changed: " + name)
    require(stock["source_receipt_sha256"] == sha(out / "stage-source.json")
            and stock["current_step4_sha256"] == donor_stock["current_step4_sha256"]
            and stock["environment"] == donor_stock["environment"] and stock["runtime"] == donor_stock["runtime"],
            "source/runtime/environment binding differs")
    require(stock["fresh_candidate_modules"] == context["plan"]["candidate_modules"]
            and stock["reused_project_modules"] == context["plan"]["reused_project_modules"], "build/reuse population differs")
    require(stock["packet_sources_sha256"] == {m: sha_bytes(data) for m, data in sources.items()}, "packet source census differs")
    actual_packet = {p.relative_to(out / "packet/source").as_posix() for p in (out / "packet/source").rglob("*.lean")}
    require(actual_packet == {q.module_path(m).as_posix() for m in sources}, "packet files missing or added")
    for module, data in sources.items():
        require((out / "packet/source" / q.module_path(module)).read_bytes() == data, "packet source changed: " + module)
    sequence = ["compiler-version", "compiler-path"] + [item[0] for item in context["plan"]["phases"]]
    require(stock["command_sequence"] == sequence and set(stock["commands"]) == set(sequence), "fixture-first command sequence differs")
    env_plan = {"compiler-version": ["lake", "env", "lean", "--version"],
                "compiler-path": ["lake", "env", "bash", "-c", "command -v lean"]}
    for tag, argv in env_plan.items():
        command, text = direct.verify_command(q, out, tag, stock["commands"][tag], argv)
        require(command["cwd"] == str(stage), "environment command used wrong stage")
        require(text.strip() == stock["environment"]["compiler"] if tag == "compiler-version" else
                Path(text.strip()).resolve() == Path(stock["environment"]["compiler_file"]["path"]).resolve(),
                "executed compiler identity differs")
    profile = q.direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    for item in context["plan"]["phases"]:
        tag, kind, module = item
        argv, _ = direct.compile_command(q, stage, out, item, profile)
        command, text = direct.verify_command(q, out, tag, stock["commands"][tag], argv,
                                               rejections.get(module) if kind == "packet" else None)
        require(command["cwd"] == str(stage), "compile command used wrong stage")
        if module == mapping["control_module_prefix"] + "Positive":
            q.checks.check_stock_log(text, ["R2ProbeControl.actual"])
        if module == CONSUMER:
            require(q.checks.check_stock_log(text, [r["root"] for r in context["roots"]]) == stock["axioms"], "axiom receipt differs")
    mandatory = {"candidate-objects/" + q.module_path(m).with_suffix(".olean").as_posix() for m in mapping["candidate_modules"]}
    mandatory |= {"retained-objects/" + q.module_path(m).with_suffix(".olean").as_posix() for m in
                  context["plan"]["fixture_modules"] + [CONSUMER, mapping["control_module_prefix"] + "Positive"]}
    actual_objects = {str(p.relative_to(out)) for folder in ("candidate-objects", "retained-objects")
                      for p in (out / folder).rglob("*") if p.is_file()}
    q.validate_object_population(mandatory, stock["retained_objects"], actual_objects)
    for relative, digest in stock["retained_objects"].items():
        live = stage / ".lake/build/lib/lean" / relative.removeprefix("candidate-objects/") if relative.startswith("candidate-objects/") \
            else out / "objects" / relative.removeprefix("retained-objects/")
        require(sha(out / relative) == sha(live) == digest, "retained/live object changed: " + relative)
    require(direct.project_object_inventory(q, stage, mapping["candidate_modules"]) == stock["project_object_sha256"],
            "new candidate object population/bytes changed")
    require(set(stock["project_source_sha256"]) == set(mapping["candidate_modules"]), "new candidate source population differs")
    for module, digest in stock["project_source_sha256"].items():
        relative = q.module_path(module)
        require(sha(out / "project-sources" / relative) == sha(stage / relative) == digest ==
                context["candidate_sources"][module]["sha256"], "new candidate source changed")
    return q, stock, context


def audit_graph(q, graph, context, mapping):
    """Graph-policy helper; public CLI obtains context only from verify_stock."""
    require_mapping_identity(mapping)
    roots = [(r["root"], r["module"]) for r in mapping["roots"]]
    require(context["roots"] == mapping["roots"], "wrong exact seven-root selection")
    before = sha(graph)
    base = q.audit_graph(graph, roots, context["plan"]["project_modules"], SCOPE,
                         {"forbidden_exact_additions": mapping["forbidden_declarations"]})
    require(base["sha256"] == before, "graph changed during original auditor")
    nodes = {}
    with graph.open() as stream:
        for line in stream:
            row = json.loads(line, object_pairs_hook=unique_object)
            if "schema" in row:
                break
            nodes[row["name"]] = (row["module"], set().union(*(row[c] for c in CHANNELS)))
    require(sha(graph) == before, "graph changed during per-root read")
    results = []
    for row in mapping["roots"]:
        reached, pending, origins = set(), [row["root"]], {}
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            require(name in nodes, "open per-root graph edge: " + name)
            module, refs = nodes[name]
            if name in mapping["origin_bindings"]:
                require(module == mapping["origin_bindings"][name], "wrong intermediate origin: " + name)
                origins[name] = module
            reached.add(name)
            pending.extend(refs - reached)
        missing = set(row["required_reachable"]) - reached
        require(not missing, row["unit_id"] + " missing required actual supplier: " + ", ".join(sorted(missing)))
        results.append({"root": row["root"], "reachable": len(reached), "checked_origins": origins,
                        "required_reachable": row["required_reachable"]})
    return {"status": "PASS_SEVEN_PER_ROOT_ACTUAL_INPUTS_ORIGINS_AND_EXCLUSIONS", "graph_sha256": before,
            "mapping_sha256": MAPPING_SHA256, "existing_audit": base, "profiles": results,
            "graph_authentication": "HELPER_ONLY; CLI requires authenticated stock and actual exporter commands",
            **disposition()}


def closure(args):
    repo, stage, out = args.repo, args.stage, args.out
    q, stock, context = verify_stock(repo, args.head, stage, out)
    _, direct = load_tools(repo)
    mapping = load_mapping(repo)
    exporter = repo / "verification/step4-pr333/Step4Closure.lean"
    require(exporter.read_bytes() == q.git(repo, "show", direct.narrow.BASE + ":verification/step4-pr333/Step4Closure.lean"),
            "original four-channel exporter changed")
    objects, graph, driver = out / "objects", out / GRAPH_FILE, out / "Actual7Closure.lean"
    with driver.open("x") as stream:
        stream.write(direct.closure_source(q, context["roots"], graph))
    commands = q.Commands(stage, out)
    commands.run("actual7-exporter-build", q.lean(objects, "--root=" + str(exporter.parent), "-o", objects / "Step4Closure.olean", exporter))
    commands.run("actual7-four-channel-export", q.lean(objects, "--tstack=400000", driver))
    result = audit_graph(q, graph, context, mapping)
    verify_stock(repo, args.head, stage, out)
    record = {"schema": "S3_ACTUAL7_CLOSURE_V1", "status": "PASS_AUTHENTICATED_SEVEN_ROOT_FOUR_CHANNEL_CLOSURE",
              "head": args.head, "tree": context["tree"], "scope": SCOPE,
              "stock_sha256": sha(out / STOCK_FILE), "context_sha256": sha(out / "context.json"),
              "exporter_sha256": sha(exporter), "exporter_object_sha256": sha(objects / "Step4Closure.olean"),
              "export_driver_sha256": sha(driver), "commands": {t: sha(out / (t + ".command.json")) for t in
                  ("actual7-exporter-build", "actual7-four-channel-export")}, "closure_policy": result, **disposition()}
    save(out / CLOSURE_FILE, record)
    verify_closure(repo, args.head, stage, out)


def verify_closure(repo, head, stage, out):
    q, stock, context = verify_stock(repo, head, stage, out)
    _, direct = load_tools(repo)
    record = read(out / CLOSURE_FILE)
    require(record["schema"] == "S3_ACTUAL7_CLOSURE_V1"
            and record["status"] == "PASS_AUTHENTICATED_SEVEN_ROOT_FOUR_CHANNEL_CLOSURE"
            and record["head"] == head and record["tree"] == context["tree"] and record["scope"] == SCOPE
            and all(record[k] == v for k, v in disposition().items()), "closure source/scope/disposition differs")
    require(record["stock_sha256"] == sha(out / STOCK_FILE) and record["context_sha256"] == sha(out / "context.json"),
            "closure prerequisite receipt changed")
    exporter = repo / "verification/step4-pr333/Step4Closure.lean"
    objects, graph, driver = out / "objects", out / GRAPH_FILE, out / "Actual7Closure.lean"
    require(exporter.read_bytes() == q.git(repo, "show", direct.narrow.BASE + ":verification/step4-pr333/Step4Closure.lean")
            and sha(exporter) == record["exporter_sha256"] and sha(objects / "Step4Closure.olean") == record["exporter_object_sha256"],
            "exporter source/object changed")
    require(driver.read_text() == direct.closure_source(q, context["roots"], graph)
            and sha(driver) == record["export_driver_sha256"], "seven-root export driver changed")
    plan = {"actual7-exporter-build": q.lean(objects, "--root=" + str(exporter.parent), "-o", objects / "Step4Closure.olean", exporter),
            "actual7-four-channel-export": q.lean(objects, "--tstack=400000", driver)}
    require(set(record["commands"]) == set(plan), "export command census differs")
    for tag, argv in plan.items():
        command, _ = direct.verify_command(q, out, tag, record["commands"][tag], argv)
        require(command["cwd"] == str(stage), "export command used wrong stage")
    require(record["closure_policy"] == audit_graph(q, graph, context, load_mapping(repo)), "four-channel policy receipt differs")
    return record


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("plan", "stock", "closure", "verify"))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--head", required=True)
    parser.add_argument("--stage", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--direct-out", type=Path, help="verified same-head/same-stage direct4 evidence; required for plan and stock")
    args = parser.parse_args(argv)
    args.repo, args.stage, args.out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    if args.direct_out is not None:
        args.direct_out = args.direct_out.resolve()
    if args.phase in {"plan", "stock"}:
        require(args.direct_out is not None, "same-head direct4 evidence is required")
    if args.phase == "plan":
        _, _, context, _, _, _, _ = authoritative_context(args.repo, args.head, args.stage, args.direct_out)
        require(not args.out.exists(), "fresh plan output required")
        args.out.mkdir(parents=True)
        save(args.out / "source-plan.json", {**context, "status": "VERIFIED_PREREQUISITE_PLAN_ONLY", **disposition()})
        print("VERIFIED_PREREQUISITE_PLAN_ONLY")
    elif args.phase == "stock":
        stock(args)
        print("PASS_FIXTURE_FIRST_SEVEN_EXACT_TYPES_BINDERS_UNIVERSES_AXIOMS_CONTROLS")
    elif args.phase == "closure":
        closure(args)
        print("PASS_AUTHENTICATED_SEVEN_ROOT_FOUR_CHANNEL_CLOSURE")
    else:
        verify_closure(args.repo, args.head, args.stage, args.out)
        print("PASS_REVERIFIED_SEVEN_ROOT_STOCK_AND_CLOSURE")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)

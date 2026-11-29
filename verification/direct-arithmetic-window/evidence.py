#!/usr/bin/env python3
"""Validate complete, same-candidate evidence; absence never means acceptance."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import routes

HERE = Path(__file__).resolve().parent
PHASES = ("source-lock", "checker-preflight", "supplier-frontier", "native-frontier",
          "common-terminal", "independent-replay", "alternate-checker", "check-generated")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_PHASES = ("supplier-frontier", "native-frontier", "common-terminal")
IDENTITY = ("head", "tree", "run_id", "run_attempt")
SOURCE_IDENTITY = ("head", "tree", "original_commit", "source_toolchain", "mathlib",
                   "source_lock_sha256", "ownership_sha256", "compatibility_sha256")
STOCK_MODULE = "Zeta23.RHReference.DirectWindowAdapter"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def inventory(path):
    return {p.relative_to(path).as_posix(): digest(p) for p in sorted(path.rglob("*"))
            if p.is_file() and p != path / "qualification.json"}


def same_identity(left, right, label):
    require(all(left.get(k) and left.get(k) == right.get(k) for k in IDENTITY),
            "mixed candidate/run/attempt: " + label)


def source_identity(source):
    return {key: source[key] for key in SOURCE_IDENTITY}


def fresh_replay_path(common, replay):
    """Reject reused paths before staging, including aliases and either nesting direction."""
    common, resolved = common.resolve(), replay.resolve()
    require(common != resolved and common not in resolved.parents and resolved not in common.parents,
            "replay stage aliases or nests the common stage")
    require(not replay.exists() and not replay.is_symlink(), "replay stage already exists")
    return resolved


def project_artifacts(stage):
    """Bind all project build/configuration bytes, excluding separately pinned dependencies."""
    cache = stage / ".lake"
    require(cache.is_dir() and not cache.is_symlink(), "missing or aliased replay project cache")
    files = {}
    for entry in sorted(cache.iterdir()):
        require(not entry.is_symlink(), "symlink in replay project cache")
        if entry.name == "packages":
            continue
        paths = [entry] if entry.is_file() else sorted(entry.rglob("*"))
        for path in paths:
            require(not path.is_symlink(), "symlink in replay project artifacts")
            if path.is_file():
                files[path.relative_to(stage).as_posix()] = digest(path)
    return files


def command_records(path, required):
    commands = read(path / "commands.json")
    require(commands and isinstance(commands, list), "missing actual command evidence")
    require(len(commands) == len(required) and {c["log"] for c in commands} == {n + ".log" for n in required},
            "missing, duplicate, or unexpected phase command")
    for command in commands:
        require(command["exit_code"] == 0 and command["argv"] and command["duration_seconds"] >= 0,
                "failed or unrecorded command")
        log = path / command["log"]
        require(log.is_file() and digest(log) == command["log_sha256"], "command log mismatch")
    return commands


def validate_commands(path, phase, route=routes.DEFAULT):
    selected = routes.profile(route)
    required = {
        "source-lock": {"source-controls", "source-controls-optimized"},
        "checker-preflight": {"audit-controls", "checker-controls"},
        "supplier-frontier": {"source-compiler", "build", "audit"},
        "native-frontier": {"source-compiler", "build", "audit"},
        "common-terminal": {"source-compiler", "build", "audit", "expected-type"},
        "independent-replay": {"reconstruct-source", "replay-mathlib-cache", "prepare-replay-dependencies",
                               "replay-supplier-frontier", "replay-native-frontier", "replay-common-terminal",
                               "compare-replay", "source-compiler", "stock-kernel", "fresh-stock-kernel",
                               "replay-source-after"},
        "alternate-checker": {"authenticate-independent-replay", "export-solution", "judge-version", "comparator"},
        "check-generated": {"canonical-generated-state", "candidate-source-policy"},
    }[phase] | {"source-after"}
    if not selected["legacy"] and phase == "native-frontier":
        required.add("expected-type")
    commands = command_records(path, required)
    if phase == "independent-replay":
        indexed = {c["log"]: c for c in commands}
        for name, flags in (("stock-kernel", ["--verbose"]), ("fresh-stock-kernel", ["--fresh", "--verbose"])):
            tail = ["lake", "env", "leanchecker", *flags, selected["stock_module"]]
            require(indexed[name + ".log"]["argv"][-len(tail):] == tail,
                    "missing actual " + name + " invocation")
    return commands


def validate_audits(path, phase, route=routes.DEFAULT):
    selected = routes.profile(route)
    manifest = read(selected["roots_path"])
    expected_schema = "DIRECT_WINDOW_ROOTS_V1" if selected["legacy"] else "DIRECT_DISPLACEMENT_ROOTS_V1"
    require(manifest["schema"] == expected_schema, "wrong route root schema")
    require(len({r["name"] for r in manifest["roots"]}) == len(manifest["roots"]), "duplicate route root")
    specs = [r for r in manifest["roots"] if r["phase"] == phase]
    if not specs:
        return {}
    audit = path / "audit"
    require({p.stem for p in audit.glob("*.json")} == {s["name"] for s in specs},
            "wrong/missing audited root inventory")
    results = {}
    for spec in specs:
        row = read(audit / (spec["name"] + ".json"))
        require(row["schema"] == "DIRECT_WINDOW_AUDIT_V1" and row["root"] == spec["name"]
                and row["role"] == spec["role"] and row["complete_structural_edges"] is True,
                "audit root/policy mismatch")
        require(set(row["axioms"]) <= AXIOMS and len(set(row["axioms"])) == len(row["axioms"]),
                "forbidden or duplicate axiom")
        require(set(row["required"]) == set(spec["required"]) and row["type"] and row["type_expr"],
                "audit requirements/type missing")
        require(row["direct"] == sorted(spec["direct"]), "audit direct dependency requirements differ")
        forbidden = set(spec.get("forbidden", []))
        require(row.get("forbidden", []) == sorted(forbidden), "audit forbidden dependency requirements differ")
        if spec["exact_type"]:
            require(row["type"] == spec["exact_type"], "wrong exact terminal statement")
        edges = audit / (spec["name"] + ".edges.jsonl")
        names = set()
        with edges.open() as f:
            for line in f:
                edge = json.loads(line)
                require(set(edge) == {"name", "module", "type_refs", "value_refs", "structural_refs"},
                        "incomplete declaration edge record")
                require(edge["name"] not in names and bool(edge["module"]), "duplicate/missing origin")
                names.add(edge["name"])
        require(len(names) == row["count"] and spec["name"] in names
                and set(spec["required"]) <= names, "incomplete dependency closure")
        require(not names.intersection(forbidden), "forbidden route dependency in complete closure")
        with edges.open() as f:
            for line in f:
                edge = json.loads(line)
                for key in ("type_refs", "value_refs", "structural_refs"):
                    # Structural metadata concatenates the inductive family,
                    # constructors, and each recursor RHS. Repeated references
                    # are part of that complete emitted list. Type/value refs
                    # each come from one NameSet and must remain unique.
                    canonical = sorted(edge[key]) if key == "structural_refs" else sorted(set(edge[key]))
                    require(edge[key] == canonical, "noncanonical/duplicate dependency edges")
                    require(set(edge[key]) <= names, "dependency edge leaves inspected closure")
                if not selected["legacy"] and edge["name"] == spec["name"]:
                    require(set(spec["direct"]) <= set(edge["value_refs"]), "missing required direct proof edge")
        results[spec["name"]] = digest(edges)
    return results


def compare_root_files(reference, replayed, name):
    """Compare complete deterministic metadata and every type/value/structural edge."""
    metadata = name + ".json"
    edges = name + ".edges.jsonl"
    require(read(reference / metadata) == read(replayed / metadata), "replay root metadata differs: " + name)
    require(digest(reference / metadata) == digest(replayed / metadata),
            "replay root receipt bytes differ: " + name)
    require(digest(reference / edges) == digest(replayed / edges), "replay complete edges/origins differ: " + name)
    return {"metadata_sha256": digest(replayed / metadata), "edges_sha256": digest(replayed / edges)}


def compare_replay(reference, replayed, source_file, context_file, output, route=routes.DEFAULT):
    selected = routes.profile(route)
    source, context = read(source_file), read(context_file)
    routes.validate_identity(source, selected)
    routes.validate_identity(context, selected)
    require(source["scope"] == "terminal", "replay comparison requires terminal source")
    result = {"schema": "DIRECT_WINDOW_REPLAY_COMPARISON_V1", **context,
              "source_sha256": digest(source_file), "roots_sha256": digest(selected["roots_path"]), "phases": {}}
    specs = read(selected["roots_path"])["roots"]
    for phase in AUDIT_PHASES:
        before, after = reference / phase, replayed / phase
        common, fresh = verify(before, phase, route), verify(after, phase, route)
        same_identity(common, context, phase + " reference")
        same_identity(fresh, context, phase + " replay")
        require(source_identity(read(before / "source.json")) == source_identity(source), "reference source locks differ")
        require(digest(after / "source.json") == digest(source_file), "replayed phase source differs")
        if phase != "native-frontier":
            require(digest(before / "source.json") == digest(source_file), "full reference source receipt differs")
        roots = {s["name"]: compare_root_files(before / "audit", after / "audit", s["name"])
                 for s in specs if s["phase"] == phase}
        result["phases"][phase] = {
            "reference_qualification_sha256": digest(before / "qualification.json"),
            "reference_qualification": common,
            "reference_source_identity": source_identity(read(before / "source.json")),
            "replayed_qualification_sha256": digest(after / "qualification.json"), "roots": roots}
    output.write_text(json.dumps(result, indent=2) + "\n")
    print("DIRECT_WINDOW_REPLAY_COMPARISON_PASS", source["head"], sum(len(p["roots"]) for p in result["phases"].values()))
    return result


def validate_challenge_binding(binding, context, source_sha256, tools, route=routes.DEFAULT):
    selected = routes.profile(route)
    lock = read(HERE / "SOURCE_LOCK.json")
    require(binding["schema"] == "DIRECT_WINDOW_CHALLENGE_V1", "wrong challenge binding schema")
    same_identity(binding, context, "challenge")
    routes.validate_identity(binding, selected)
    challenge_file = selected["challenge_module"] + ".lean"
    require(binding["candidate_source_sha256"] == source_sha256, "challenge source receipt differs")
    require(binding["source_toolchain"] == lock["source_toolchain"] and binding["mathlib"] == lock["mathlib"]
            and binding["source_lock_sha256"] == digest(HERE / "SOURCE_LOCK.json")
            and binding["source_sha256"] == digest(selected["home"] / "comparator" / challenge_file)
            and binding["config_sha256"] == digest(selected["config_path"])
            and binding["exporter_commit"] == lock["exporter"]["commit"], "challenge source/checker identity drift")
    require(binding["sha256"] and binding["bytes"] > 0 and
            all(binding["tool_sha256"][k] == tools[k] for k in ("source-lean", "source-lake", "exporter")),
            "challenge compiler/exporter identity differs")
    require(set(binding["input_files"]) == {"lean-toolchain", "lake-manifest.json", "lakefile.toml", challenge_file}
            and binding["input_files"][challenge_file] == binding["source_sha256"],
            "challenge input inventory differs")


def validate_export_invocation(check, solution, challenge, comparator, location):
    require(solution["stdout_sha256"] == check["solution_export_sha256"] and
            solution["stdout_bytes"] == check["solution_export_bytes"] and
            location["sha256"] == check["solution_export_sha256"],
            "fresh solution export command/archive binding differs")
    require(challenge["stdout_sha256"] == check["challenge_export_sha256"],
            "prepared challenge export command differs")
    argv = comparator["argv"]
    require(len(argv) > 2 and Path(argv[0]).name == "lake" and argv[1] == "comparator",
            "missing actual comparator invocation")
    for flag, recorded in (("--solution-from-export", solution["stdout_path"]),
                           ("--challenge-from-export", challenge["stdout_path"])):
        require(argv.count(flag) == 1 and argv.index(flag) + 1 < len(argv) and
                argv[argv.index(flag) + 1] == recorded, "comparator used a different export path: " + flag)


def validate_replay(path, source, context, route=routes.DEFAULT):
    selected = routes.profile(route)
    require(digest(path / "replay-source.json") == digest(path / "source.json"), "fresh source reconstruction differs")
    reconstruction = read(path / "reconstruction.json")
    routes.validate_identity(reconstruction, selected)
    require(reconstruction["schema"] == "DIRECT_WINDOW_RECONSTRUCTION_V1" and
            reconstruction["stage_existed_before"] is False and reconstruction["project_objects_before_build"] == {},
            "reconstruction inherited project objects")
    common, fresh = Path(reconstruction["common_stage"]), Path(reconstruction["replay_stage"])
    require(common.is_absolute() and fresh.is_absolute() and common != fresh and
            common not in fresh.parents and fresh not in common.parents, "reused or nested replay stage")
    require(reconstruction["source_sha256"] == digest(path / "replay-source.json"), "reconstruction source binding differs")
    comparison = read(path / "comparison.json")
    routes.validate_identity(comparison, selected)
    require(comparison["schema"] == "DIRECT_WINDOW_REPLAY_COMPARISON_V1" and
            comparison["source_sha256"] == digest(path / "source.json") and
            comparison["roots_sha256"] == digest(selected["roots_path"]) and set(comparison["phases"]) == set(AUDIT_PHASES),
            "missing complete replay comparison")
    same_identity(comparison, context, "replay comparison")
    expected = {r["name"] for r in read(selected["roots_path"])["roots"] if r["phase"] in AUDIT_PHASES}
    observed = set()
    for phase in AUDIT_PHASES:
        item = comparison["phases"][phase]
        donor = item["reference_qualification"]
        routes.validate_identity(donor, selected)
        replayed = path / "replayed" / phase
        actual = verify(replayed, phase, route)
        same_identity(donor, context, phase + " reference")
        same_identity(actual, context, phase + " replay")
        require(donor["phase"] == phase and donor["roots_sha256"] == digest(selected["roots_path"]) and
                item["reference_source_identity"] == source_identity(source), "reference source/root locks differ")
        require(item["replayed_qualification_sha256"] == digest(replayed / "qualification.json") and
                actual["source_sha256"] == digest(path / "source.json"), "replayed qualification/source differs")
        if phase != "native-frontier":
            require(donor["source_sha256"] == digest(path / "source.json"), "full reference source differs")
        phase_roots = set(actual["edge_digests"])
        require(set(item["roots"]) == phase_roots and set(donor["edge_digests"]) == phase_roots,
                "missing replay audit roots")
        for name, roots in item["roots"].items():
            require(name not in observed, "duplicate replay audit root")
            observed.add(name)
            metadata_key, edge_key = "audit/" + name + ".json", "audit/" + name + ".edges.jsonl"
            require(roots == {"metadata_sha256": digest(replayed / metadata_key),
                              "edges_sha256": digest(replayed / edge_key)}, "replayed root/edge receipt differs")
            require(donor["files"][metadata_key] == roots["metadata_sha256"] and
                    donor["files"][edge_key] == donor["edge_digests"][name] == roots["edges_sha256"],
                    "reference and replay complete root/edge receipts differ")
    require(observed == expected, "incomplete union of replay roots")
    replay = read(path / "replay.json")
    routes.validate_identity(replay, selected)
    require(replay["schema"] == "DIRECT_WINDOW_STOCK_REPLAY_V1" and
            replay["source_toolchain"] == source["source_toolchain"] and replay["module"] == selected["stock_module"] and
            replay["modes"] == ["stock", "fresh-stock"] and
            replay["project_artifacts_sha256"] == digest(path / "project-artifacts.json") and
            replay["replay_source_sha256"] == digest(path / "replay-source.json"), "missing stock/fresh replay evidence")
    tools = replay["tool_sha256"]
    require(set(tools) == {"source-lean", "source-lake", "source-leanchecker"} and all(tools.values()),
            "missing source kernel binary identities")
    artifacts = read(path / "project-artifacts.json")
    require(artifacts and all(k.startswith(".lake/") and not k.startswith(".lake/packages/") and
                             ".." not in Path(k).parts for k in artifacts), "invalid replay project artifact inventory")
    require(".lake/build/lib/lean/" + selected["stock_module"].replace(".", "/") + ".olean" in artifacts and
            ".lake/build/lib/lean/" + selected["solution_module"] + ".olean" in artifacts, "missing rebuilt terminal objects")


def validate_alternate(path, source, context, route=routes.DEFAULT):
    selected = routes.profile(route)
    binding = read(path / "independent-binding.json")
    routes.validate_identity(binding, selected)
    require(binding["schema"] == "DIRECT_WINDOW_INDEPENDENT_BINDING_V1", "missing independent replay binding")
    same_identity(binding, context, "alternate independent replay")
    require(binding["source_sha256"] == digest(path / "source.json") and binding["qualification_sha256"] and
            binding["project_artifacts_sha256"] and binding["replay_stage"], "incomplete independent replay binding")
    check = read(path / "checker.json")
    routes.validate_identity(check, selected)
    lock = read(HERE / "SOURCE_LOCK.json")
    require(check["judge_toolchain"] == lock["judge_toolchain"] and
            check["exporter_commit"] == lock["exporter"]["commit"] and
            check["config_sha256"] == digest(selected["config_path"]), "checker identity drift")
    require(check["solution_export_sha256"] and check["solution_export_bytes"] > 0 and
            check["challenge_export_sha256"] and check["exit_code"] == 0, "no completed independent check")
    require(all(check["tool_sha256"][k] == binding["tool_sha256"][k]
                for k in ("source-lean", "source-lake", "source-leanchecker")), "replay/export source tools differ")
    challenge = read(path / "challenge-binding.json")
    validate_challenge_binding(challenge, context, digest(path / "source.json"), check["tool_sha256"], route)
    require(challenge["sha256"] == check["challenge_export_sha256"], "judge checked a different challenge")
    challenge_path = path / "challenge-evidence"
    commands = command_records(challenge_path, {"source-compiler", "challenge-mathlib-cache", "prepare-mathlib-metadata",
                                               "build-challenge", "export-challenge", "challenge-source-after"})
    require(challenge["commands_sha256"] == digest(challenge_path / "commands.json"), "challenge command evidence differs")
    exported = next(c for c in commands if c["log"] == "export-challenge.log")
    require(exported["stdout_sha256"] == challenge["sha256"] and exported["stdout_bytes"] == challenge["bytes"],
            "challenge export command differs")
    actual_commands = {c["log"]: c for c in read(path / "commands.json")}
    validate_export_invocation(check, actual_commands["export-solution.log"], exported,
                               actual_commands["comparator.log"], read(path / "export-location.json"))
    text = (path / "comparator.log").read_text(errors="replace")
    require("Your solution is okay!" in text, "missing comparator acceptance")
    for kernel in ("Lean default", "Lean paranoid", "nanoda"):
        require(kernel + " kernel accepts the solution" in text, "missing kernel acceptance: " + kernel)


def validate(path, phase, route=routes.DEFAULT):
    selected = routes.profile(route)
    require(phase in PHASES, "unknown phase")
    source = read(path / "source.json")
    lock = read(HERE / "SOURCE_LOCK.json")
    routes.validate_identity(source, selected)
    require(source["schema"] == selected["stage_schema"] and source["development_only"] is False
            and source["fresh_project_objects"] is True,
            "development/unbound stage cannot be accepted")
    require(source["original_commit"] == lock["original"]["commit"] and
            source["source_toolchain"] == lock["source_toolchain"] and source["mathlib"] == lock["mathlib"],
            "source epoch mismatch")
    require(source["source_lock_sha256"] == digest(HERE / "SOURCE_LOCK.json") and
            source["ownership_sha256"] == digest(HERE / "OWNERSHIP.json") and
            source["compatibility_sha256"] == digest(HERE / "COMPATIBILITY.json"), "source policy mismatch")
    if phase in {"supplier-frontier", "common-terminal", "independent-replay", "alternate-checker"}:
        require(source["scope"] == "terminal", "narrow stage cannot qualify the full terminal")
    if phase == "native-frontier":
        require(source["scope"] in {"native", "terminal"}, "wrong native scope")
    commands = validate_commands(path, phase, route)
    context = read(path / "context.json")
    routes.validate_identity(context, selected)
    require(context["head"] == source["head"] and context["tree"] == source["tree"]
            and context["run_id"] and context["run_attempt"], "run/candidate context missing")
    require(read(path / "result.json") == {"phase": phase, "status": "passed", **routes.identity(selected)},
            "phase not passed")
    if phase == "check-generated":
        routes.validate_source_policy(read(path / "candidate-policy.json"), source, selected)
    if phase == "independent-replay":
        validate_replay(path, source, context, route)
    if phase == "alternate-checker":
        validate_alternate(path, source, context, route)
    if phase == "checker-preflight":
        controls = read(path / "preflight.json")
        routes.validate_identity(controls, selected)
        config = routes.comparator_config(selected)
        require(controls["accepted_clean"] is True and
                set(controls["rejected"]) == {"wrong-statement", "extra-axiom", "tampered-export"},
                "checker rejection controls incomplete")
        require("version 4.33.1" in controls["source_version"] and "version 4.36.0" in controls["judge_version"]
                and controls["exporter_commit"] == lock["exporter"]["commit"]
                and set(controls["permitted_axioms"]) == AXIOMS
                and controls["external_kernels"] == config["external_kernels"], "preflight checker configuration drift")
    return source, context, validate_audits(path, phase, route), commands


def write(path, phase, route=routes.DEFAULT):
    selected = routes.profile(route)
    source, context, edges, _ = validate(path, phase, route)
    receipt = {"schema": selected["qualification_schema"], "phase": phase,
               "head": source["head"], "tree": source["tree"],
               "run_id": context["run_id"], "run_attempt": context["run_attempt"],
               "source_sha256": digest(path / "source.json"),
               "roots_sha256": digest(selected["roots_path"]), "edge_digests": edges,
               "files": inventory(path), **routes.identity(selected)}
    (path / "qualification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("DIRECT_WINDOW_PHASE_PASS", phase, source["head"])
    return receipt


def verify(path, phase, route=routes.DEFAULT):
    selected = routes.profile(route)
    receipt = read(path / "qualification.json")
    routes.validate_identity(receipt, selected)
    source, context, edges, _ = validate(path, phase, route)
    require(receipt["schema"] == selected["qualification_schema"] and receipt["phase"] == phase and
            (receipt["head"], receipt["tree"], receipt["run_id"], receipt["run_attempt"]) ==
            (source["head"], source["tree"], context["run_id"], context["run_attempt"]), "receipt identity mismatch")
    require(receipt["source_sha256"] == digest(path / "source.json") and
            receipt["roots_sha256"] == digest(selected["roots_path"]) and
            receipt["edge_digests"] == edges and receipt["files"] == inventory(path), "receipt bytes changed")
    return receipt


def aggregate(root, output, route=routes.DEFAULT):
    selected = routes.profile(route)
    receipts = [verify(root / phase, phase, route) for phase in PHASES]
    for receipt in receipts:
        routes.validate_identity(receipt, selected)
    identities = {(r["head"], r["tree"], r["run_id"], r["run_attempt"]) for r in receipts}
    require(len(identities) == 1, "mixed candidate/run/attempt evidence")
    independent = read(root / "independent-replay/replay.json")
    alternate = read(root / "alternate-checker/checker.json")
    comparison = read(root / "independent-replay/comparison.json")
    for phase in AUDIT_PHASES:
        require(comparison["phases"][phase]["reference_qualification_sha256"] ==
                digest(root / phase / "qualification.json") and
                comparison["phases"][phase]["reference_qualification"] == read(root / phase / "qualification.json"),
                "replay used a different common reference: " + phase)
    binding = read(root / "alternate-checker/independent-binding.json")
    require(binding["qualification_sha256"] == digest(root / "independent-replay/qualification.json") and
            binding["project_artifacts_sha256"] == independent["project_artifacts_sha256"] and
            binding["source_sha256"] == independent["replay_source_sha256"] and
            binding["tool_sha256"] == independent["tool_sha256"] and
            binding["replay_stage"] == read(root / "independent-replay/reconstruction.json")["replay_stage"],
            "alternate checker did not export the qualified independent rebuild")
    preflight = read(root / "checker-preflight/preflight.json")
    require(preflight["exporter_sha256"] and
            preflight["exporter_sha256"] == alternate["tool_sha256"]["exporter"],
            "preflight and alternate checker used different exporter binaries")
    head, tree, run, attempt = identities.pop()
    value = {"schema": selected["acceptance_schema"], "status": "accepted",
             "terminal": selected["terminal"], "exact_type": "RiemannHypothesis",
             "head": head, "tree": tree, "run_id": run, "run_attempt": attempt,
             "stock_replay": independent, "checker": alternate, **routes.identity(selected),
             "receipts": {r["phase"]: digest(root / r["phase"] / "qualification.json")
                                                       for r in receipts}}
    output.write_text(json.dumps(value, indent=2) + "\n")
    print("DIRECT_WINDOW_TERMINAL_ACCEPTED", head)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=[*PHASES, "aggregate", "compare-replay"])
    p.add_argument("path", type=Path)
    p.add_argument("--verify", action="store_true")
    p.add_argument("--output", type=Path)
    p.add_argument("--reference-evidence", type=Path)
    p.add_argument("--replayed-evidence", type=Path)
    p.add_argument("--source", type=Path)
    p.add_argument("--context", type=Path)
    p.add_argument("--route", choices=routes.CHOICES, default=routes.DEFAULT)
    a = p.parse_args()
    if a.phase == "compare-replay":
        require(all((a.reference_evidence, a.replayed_evidence, a.source, a.context, a.output, a.route)),
                "compare-replay needs reference, replayed evidence, source, context, and output")
        compare_replay(a.reference_evidence, a.replayed_evidence, a.source, a.context, a.output, a.route)
    elif a.phase == "aggregate":
        require(a.output is not None, "aggregate --output required")
        aggregate(a.path, a.output, a.route)
    elif a.verify:
        verify(a.path, a.phase, a.route)
    else:
        write(a.path, a.phase, a.route)

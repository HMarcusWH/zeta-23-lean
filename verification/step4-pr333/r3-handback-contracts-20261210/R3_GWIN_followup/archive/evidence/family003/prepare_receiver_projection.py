#!/usr/bin/env python3
"""Prepare a named source projection, without invoking canonical qualification.

No Lean process, worktree, ref, central policy or inherited source is changed.
The result is a separate source-only projection of the inspected compact recipe.
"""
import argparse
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re

SEALED = "26ff6788d9bb4633273d751108b99ea205c688b9"
R7 = "7b2414b97cbfefabf15e23707d31b02708c59284"
STRICT = "75c200a9c90f96c5b67e468afd1d8a3afeda4188"
COMPACT = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
FRONTIER = "b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2"
INTEGRATED = "4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af"
PROFILE = "8f8e65664a425e1b6d3d1323d1e41df5ba7c603b7bdabe3976ddd7f253aeb272"
VERIFY = "verification/step4-pr333/"
ROOTS = ["Zeta23Arithmetic.New.Data.Different", "Zeta23.Step4Compression.Weighted.S1.Targets",
         "Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorContourShift",
         "Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorClosedEndpoint"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def constant(raw, name):
    rows = [n for n in ast.parse(raw.decode()).body if isinstance(n, ast.Assign)
            and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    require(len(rows) == 1, "constant population: " + name)
    return ast.literal_eval(rows[0].value)


def imports(raw):
    """Read only the actual import header; ignore nested Lean block comments."""
    text, out, nesting, i = raw.decode(), [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            nesting += 1
            out.extend("  ")
            i += 2
        elif nesting and text.startswith("-/", i):
            nesting -= 1
            out.extend("  ")
            i += 2
        elif not nesting and text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                break
            out.extend(" " * (end - i))
            i = end
        else:
            out.append(text[i] if not nesting or text[i] == "\n" else " ")
            i += 1
    result = []
    for line in "".join(out).splitlines():
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)", line)
        if not match:
            break
        result.extend(x for x in match.group(1).split() if x != "all")
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source-repo", type=Path, required=True)
    cli.add_argument("--history-repo", type=Path, required=True)
    cli.add_argument("--stage", type=Path, required=True)
    cli.add_argument("--report", type=Path, required=True)
    args = cli.parse_args()
    require(not args.stage.exists() and not args.report.exists(), "fresh stage/report required")
    validator = args.source_repo / (VERIFY + "r3-gwin-followup-20261210/gamma-provenance/validate.py")
    require(digest(validator.read_bytes()) == "4ac67a9852cdd18407a4bc1c04e45bd6466884b882c91e27706396009c2dedb9",
            "read-only Git helper differs")
    spec = importlib.util.spec_from_file_location("r3_readonly_git", validator)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    git = helper.GitReader(args.source_repo, args.history_repo)
    require(git.head() == SEALED, "sealed source head differs")
    policies = []

    def policy(commit, path):
        raw = git.file(commit, path)
        policies.append({"commit": commit, "path": path, "git_blob": blob(raw), "sha256": digest(raw)})
        return raw

    native = json.loads(policy(R7, "verification/opica-native-terminal/compatibility/lean-4.35.0/OVERLAY_MANIFEST.json"))
    strict = json.loads(policy(STRICT, "verification/opica-strict-step4/SOURCE_POLICY.json"))
    compact = json.loads(policy(COMPACT, "verification/compact-window/SOURCE_POLICY.json"))
    later = json.loads(policy(INTEGRATED, "verification/opica-round7/COMPATIBILITY_V3.json"))
    count = json.loads(policy(SEALED, VERIFY + "integration-20261209/analytic/compatibility/manifest.json"))
    require(len(native["replacements"]) == 20 and len(strict["overlays"]) == 2 and
            len(compact["modules"]) == 8 and len(later["rows"]) == 12 and len(count["rows"]) == 1,
            "inspected recipe population changed")
    native_rows = {r["destination"]: r for r in native["replacements"]}
    strict_rows = {r["path"]: r for r in strict["modules"]}
    compact_rows = {r["path"]: r for r in compact["modules"]}
    later_rows = {r["path"]: r for r in later["rows"]}
    count_rows = {r["path"]: r for r in count["rows"]}
    tree = git.read(["ls-tree", "-r", "-z", R7, "--", "Zeta23", "Zeta23Arithmetic"])
    base = {r.split(b"\t")[1].decode() for r in tree.split(b"\0") if r}
    changes = git.read(["diff", "--name-status", "--no-renames", COMPACT, FRONTIER, "--", "Zeta23"])
    frontier = {p: status for status, p in (r.split("\t") for r in changes.decode().splitlines())}
    refactored = {"Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean",
                  "Zeta23/OPICATerminal/DisplacementGrowth.lean", "Zeta23/OPICATerminal/LiteralEnergyGrowth.lean",
                  "Zeta23/OPICATerminal/PowerDetectorSupply.lean"}
    sources, payloads, edges, external = {}, {}, {}, set()

    def source(module):
        path = module.replace(".", "/") + ".lean"
        transformations = []
        if path.startswith(("Zeta23/Step4Compression/", "Zeta23Arithmetic/Research/Step4Compression/")):
            origin = SEALED
        elif path in frontier:
            require(frontier[path] == "A" or frontier[path] == "M" and path in refactored,
                    "unreviewed frontier source operation: " + path)
            origin = FRONTIER
        elif path in compact_rows:
            origin = COMPACT
        elif path in strict_rows:
            origin = STRICT
        else:
            require(path in base, "source has no inspected compact recipe origin: " + path)
            origin = R7
        raw = git.file(origin, path)
        require(raw == git.file(SEALED, path), "current source differs from recipe preimage: " + path)
        original = raw
        if path in strict_rows:
            r = strict_rows[path]
            require(blob(raw) == r["git_blob"] and digest(raw) == r["sha256"], "strict source identity")
        if path in compact_rows:
            r = compact_rows[path]
            require(blob(raw) == r["git_blob"] and digest(raw) == r["sha256"], "compact source identity")
        if path in native_rows:
            r = native_rows[path]
            require(blob(raw) == r["historical_git_blob"], "native replacement preimage: " + path)
            after = git.file(R7, r["replacement_path"])
            require(blob(after) == r["replacement_git_blob"], "native replacement postimage: " + path)
            transformations.append({"kind": "R7_native_exact_replacement", "before_sha256": digest(raw),
                                    "after_sha256": digest(after), "policy_row": r})
            raw = after
        if path in strict["overlays"]:
            r = strict["overlays"][path]
            require(blob(raw) == r["original_git_blob"] and digest(raw) == r["original_sha256"], "strict replacement preimage")
            after = git.file(STRICT, r["path"])
            require(blob(after) == r["git_blob"] and digest(after) == r["sha256"], "strict replacement postimage")
            transformations.append({"kind": "strict_exact_replacement", "before_sha256": digest(raw),
                                    "after_sha256": digest(after), "policy_row": r})
            raw = after
        if path in later_rows:
            r = later_rows[path]
            require(blob(raw) == r["before"], "R7 successor preimage")
            before = raw
            for edit in r["replacements"]:
                a, b = edit["before"].encode(), edit["after"].encode()
                require(raw.count(a) == 1, "R7 successor exact operation count")
                raw = raw.replace(a, b)
            require(blob(raw) == r["after"], "R7 successor postimage")
            transformations.append({"kind": "R7_V3_exact_replacement", "before_sha256": digest(before),
                                    "after_sha256": digest(raw), "policy_row": r})
        if path in count_rows:
            r = count_rows[path]
            require(blob(raw) == r["before_git_blob"] and digest(raw) == r["before_sha256"], "CountByIntegral preimage")
            before = raw
            for edit in r["replacements"]:
                a, b = edit["before"].encode(), edit["after"].encode()
                require(raw.count(a) == 1, "CountByIntegral exact operation count")
                raw = raw.replace(a, b)
            require(blob(raw) == r["after_git_blob"] and digest(raw) == r["after_sha256"], "CountByIntegral postimage")
            transformations.append({"kind": "authorized_CountByIntegral_transport", "before_sha256": digest(before),
                                    "after_sha256": digest(raw), "policy_row": r})
        sources[module] = {"path": path, "origin_commit": origin, "committed_preimage_blob": blob(original),
                           "committed_preimage_sha256": digest(original), "effective_blob": blob(raw),
                           "effective_sha256": digest(raw), "effective_bytes": len(raw),
                           "transformations": transformations}
        payloads[module] = raw
        return raw

    todo = list(ROOTS)
    while todo:
        module = todo.pop()
        if module in sources:
            continue
        raw = source(module)
        dependencies = imports(raw)
        edges[module] = dependencies
        for dep in dependencies:
            if dep.startswith(("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")):
                todo.append(dep)
            else:
                external.add(dep)
    configs = [constant(policy(R7, "verification/opica-native-terminal/epoch.py"), "CONFIG"),
               constant(policy(STRICT, "verification/opica-strict-step4/stage.py"), "LAKE_CONFIG"),
               constant(policy(COMPACT, "verification/compact-window/stage.py"), "LAKE_CONFIG")]
    config = "".join(configs)
    for name in ("NativeWindowsSolution", "NativeDisplacementSolution"):
        config += '\n[[lean_lib]]\nname = "' + name + '"\nsrcDir = "native_three_comparator"\n'
    require(digest(config.encode()) == PROFILE, "canonical compact Lake profile reconstruction differs")
    scope = json.loads(policy(SEALED, VERIFY + "integration-20261209/analytic/scopes.json"))["scopes"]["family003"]
    fixture_payloads = {}
    for fixture in scope["fixtures"]:
        raw = git.file(SEALED, fixture["path"])
        require(digest(raw) == fixture["sha256"], "fixture reviewed bytes differ")
        fixture_payloads[fixture["module"]] = raw
    for module in ROOTS[:2]:
        path = module.replace(".", "/") + ".lean"
        require(git.file("35de178dbbca5700ec884f368ec7849075a296fe", path) == git.file(SEALED, path),
                "independent fixture definition source changed")
    require(git.head() == SEALED, "source HEAD changed during preparation")
    args.stage.mkdir(parents=True)
    for module, raw in payloads.items():
        target = args.stage / "sources" / sources[module]["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    for module, raw in fixture_payloads.items():
        target = args.stage / "fixtures" / (module.replace(".", "/") + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    (args.stage / "inspected-compact-lakefile.toml").write_text(config)
    report = {"schema": "R3_FAMILY003_NARROW_SOURCE_PROJECTION_V1",
              "status": "PREPARED_SOURCE_ONLY_NOT_CANONICAL_PREPARATION",
              "source_head": SEALED, "source_tree": git.commit(SEALED)["tree"],
              "stage": str(args.stage), "roots": scope["roots"], "fixtures": scope["fixtures"],
              "sources": sources, "imports": edges, "external_imports": sorted(external),
              "source_count": len(sources), "source_bytes": sum(len(v) for v in payloads.values()),
              "modified_source_count": sum(bool(r["transformations"]) for r in sources.values()),
              "bulk_mathlib_importers": sorted(m for m, ds in edges.items() if "Mathlib" in ds),
              "policy_inputs": policies, "compact_lakefile_sha256": PROFILE,
              "source_validation_scope": "exact named Git origins and transport preimages/postimages; no original preparer receipt synthesized",
              "required_execution_order": ["fresh fixture dependencies", "both literal fixtures", "external proof dependencies and proof", "receiver candidate modules", "composition", "six exact types/binders/axioms", "designated positive and negative controls", "closure", "alternate", "independent repeat"],
              "external_proof_prepared_here": False, "rellich_transport_prepared_here": False,
              "compiled_project_objects": 0, "target_root_checks": 0, "proof_acceptance": False,
              "canonical_admission": False, "canonical_preparer_executed": False,
              "compiler_executed": False, "central_policy_modified": False}
    args.report.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:report[k] for k in ("status","source_count","source_bytes","modified_source_count","bulk_mathlib_importers")}),flush=True)


if __name__ == "__main__":
    main()

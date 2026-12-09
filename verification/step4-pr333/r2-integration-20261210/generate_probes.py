#!/usr/bin/env python3
"""Generate source-bound Round 2 comparison probes; this never runs Lean.

Expected files are copied byte-for-byte under stable module aliases outside the
repository. Consumers reuse the existing rigid universe/type/binder comparator.
Generation, lexical checks, and donor receipts are not composed-head acceptance.
"""

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DEFAULT_REPO = HERE.parents[2]
SCHEMA = "STEP4_R2_SUPPLEMENTAL_ROOTS_V1"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
LANE_COUNTS = {"R2-01": 3, "R2-02": 8, "R2-03": 10, "R2-04": 3,
               "R2-05": 18, "R2-06": 7, "R2-07": 10, "R2-08": 2}
SCOPE_COUNTS = {"s3-kernel-rank": 1, "s3-actual": 2, "physical-transfer": 8,
                "selected-scalar": 1, "selected-actual": 9,
                "universal-clearance": 3, "actual-clearance": 8,
                "balanced-tolerance": 4, "window-countermodel": 6,
                "s1-obstructions": 7, "s2-endpoint-generic": 2,
                "s2-quantization": 4, "s2-growth": 1, "s2-endpoint-actual": 3,
                "gwin-decay": 2}
CLAIMS = ["RH_OPEN", "C1_OPEN", "STEP4_INDEPENDENT_SUPPLIER_OPEN"]
COMPARATORS = ["verification/step4-pr333/integration-20261209/analytic/checks.py",
               "verification/step4-pr333/intake_successor.py",
               "verification/step4-pr333/intake_gate.py"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_path(repo, relative):
    require(isinstance(relative, str) and relative and "\\" not in relative,
            "invalid repository path")
    path = PurePosixPath(relative)
    require(not path.is_absolute() and ".." not in path.parts
            and path.as_posix() == relative, "noncanonical repository path")
    target = (repo / relative).resolve()
    require(repo in target.parents, "source path escapes repository")
    return target


def validate_binding(repo, path, sha256, git_blob=None):
    data = source_path(repo, path).read_bytes()
    require(digest(data) == sha256, "source SHA-256 mismatch: " + path)
    if git_blob is not None:
        require(blob(data) == git_blob, "source Git blob mismatch: " + path)
    return data


def validate_registry(record, repo, *, check_files=True):
    require(record.get("schema") == SCHEMA, "registry schema")
    require((record.get("original_contract_units"), record.get("original_expected_files"),
             record.get("original_registries")) == (186, 136, 5), "original scope denominator")
    require(record.get("original_contract_discharge") == []
            and record.get("independent_supplier_admitted") is False
            and record.get("proof_acceptance") is False, "registry admission changed")
    require(record.get("claim_status") == CLAIMS, "claim status changed")
    require(record.get("allowed_axioms") == ["propext", "Classical.choice", "Quot.sound"],
            "allowed axiom policy changed")
    require(record.get("compiler") == {
        "lean_version": "4.35.0", "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        "mathlib_commit": "56a005855ea17e0b0958f73ec801ae140b0a1679"}, "compiler epoch")
    roots, fixtures, scopes = record["roots"], record["fixtures"], record["scopes"]
    require(record.get("root_count") == len(roots) == len({r["root"] for r in roots}) == 61,
            "root population")
    require(len({r["id"] for r in roots}) == 61, "duplicate root ID")
    require(Counter(r["lane"] for r in roots) == LANE_COUNTS, "lane population")
    require(Counter(r["scope"] for r in roots) == SCOPE_COUNTS
            and set(scopes) == set(SCOPE_COUNTS), "scope population")
    kinds = Counter(r["kind"] for r in roots)
    require(record.get("new_theorem_count") == kinds["new_theorem_candidate"] == 58
            and record.get("existing_root_expectation_count") ==
            kinds["existing_root_supplemental_expectation"] == 3
            and len(kinds) == 2, "new versus existing roots")
    require(len(fixtures) == len({f["path"] for f in fixtures}) ==
            len({f["module"] for f in fixtures}) == 19, "fixture population")
    fixture_map = {f["path"]: f for f in fixtures}
    require(set(fixture_map) == {r["fixture"] for r in roots}, "unreferenced or missing fixture")
    for row in roots:
        require(all(NAME.fullmatch(row[field]) for field in ("root", "expected", "module", "fixture_module")),
                "invalid Lean declaration/module name")
        require(row["source"] == row["module"].replace(".", "/") + ".lean",
                "candidate module/path mapping")
        require(row["fixture_module"] == fixture_map[row["fixture"]]["module"],
                "fixture module/path mapping")
        require(row["proof_acceptance"] is False and row["original_unit_discharge"] == []
                and row["composed_status"] == "NOT_RUN_ON_COMPOSED_HEAD", "root admission changed")
        require((row["lane"] == "R2-01") ==
                (row["kind"] == "existing_root_supplemental_expectation"), "S3 root kind")
        if check_files:
            validate_binding(repo, row["source"], row["source_sha256"], row["source_blob"])
    for fixture in fixtures:
        require(fixture["historical_original_registry_fixture"] is False,
                "supplemental fixture relabelled as original")
        if check_files:
            validate_binding(repo, fixture["path"], fixture["sha256"], fixture["blob"])
    for name, cfg in scopes.items():
        expected = [r["id"] for r in roots if r["scope"] == name]
        require(cfg["root_ids"] == expected and len(expected) == SCOPE_COUNTS[name],
                "scope root mapping")
        require(cfg["epoch"] == "compact" and cfg["execution_class"] in
                {"COMPACT_GENERIC", "COMPACT_ACTUAL_ARITHMETIC"}, "scope execution class")
    require([c["path"] for c in record["comparators"]] == COMPARATORS, "comparator population")
    if check_files:
        for item in record["comparators"]:
            validate_binding(repo, item["path"], item["sha256"])
    return record


def load_comparator(repo):
    path = repo / COMPARATORS[0]
    spec = importlib.util.spec_from_file_location("r2_inherited_analytic_checks", path)
    require(spec is not None and spec.loader is not None, "comparator loader unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def module_stem(scope):
    return "".join(part.capitalize() for part in scope.split("-"))


def source_imports(text):
    """Read the import header, ignoring nested Lean comments and quoted text."""
    cleaned, index, depth = [], 0, 0
    while index < len(text):
        pair = text[index:index + 2]
        if pair == "/-":
            depth += 1
            cleaned.extend("  ")
            index += 2
        elif depth and pair == "-/":
            depth -= 1
            cleaned.extend("  ")
            index += 2
        elif depth:
            cleaned.append("\n" if text[index] == "\n" else " ")
            index += 1
        elif pair == "--":
            end = text.find("\n", index)
            end = len(text) if end < 0 else end
            cleaned.extend(" " * (end - index))
            index = end
        elif text[index] == '"':
            cleaned.append(" ")
            index += 1
            while index < len(text):
                char = text[index]
                cleaned.append("\n" if char == "\n" else " ")
                index += 1
                if char == "\\" and index < len(text):
                    cleaned.append("\n" if text[index] == "\n" else " ")
                    index += 1
                elif char == '"':
                    break
        else:
            cleaned.append(text[index])
            index += 1
    require(depth == 0, "unterminated Lean comment while planning imports")
    modules = []
    for line in "".join(cleaned).splitlines():
        match = re.fullmatch(r"\s*(?:(?:public|meta)\s+)*import\s+(.+?)\s*", line)
        if match:
            for name in match.group(1).split():
                require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name),
                        "unsupported Lean module name in import planning")
                modules.append(name)
    return modules


def candidate_build_plan(record, repo, rows):
    """Order fresh registered modules by source imports, including narrow support.

    This is import staging, not a proof-dependency or acceptance audit. Repository
    helpers between two registered modules are followed as well. External package
    modules remain the authenticated stage's responsibility.
    """
    registered = {}
    for row in record["roots"]:
        binding = {key: row[key] for key in ("source", "source_sha256", "source_blob")}
        require(row["module"] not in registered or registered[row["module"]] == binding,
                "inconsistent candidate module binding")
        registered[row["module"]] = binding
    requested = {row["module"] for row in rows}
    import_cache = {}

    def imports(module):
        if module not in import_cache:
            path = source_path(repo, module.replace(".", "/") + ".lean")
            import_cache[module] = source_imports(path.read_text()) if path.is_file() else []
        return import_cache[module]

    def reached(starts):
        seen, pending = set(), list(starts)
        while pending:
            module = pending.pop()
            if module not in seen:
                seen.add(module)
                pending.extend(imports(module))
        return seen & registered.keys()

    fixture_paths = {row["fixture"] for row in rows}
    fixture_prerequisites = {}
    required = set(requested)
    for fixture in record["fixtures"]:
        if fixture["path"] not in fixture_paths:
            continue
        prerequisites = reached(source_imports(source_path(repo, fixture["path"]).read_text()))
        own_candidates = {row["module"] for row in rows if row["fixture"] == fixture["path"]}
        require(not prerequisites & own_candidates,
                "literal fixture imports its candidate: " + fixture["path"])
        fixture_prerequisites[fixture["module"]] = sorted(prerequisites)
        required.update(prerequisites)
    dependencies = {}
    pending = list(required)
    while pending:
        module = pending.pop()
        if module in dependencies:
            continue
        deps = reached(imports(module))
        require(module not in deps, "candidate import cycle: " + module)
        dependencies[module] = sorted(deps)
        required.update(deps)
        pending.extend(deps)

    ordered, complete, active = [], set(), set()

    def visit(module):
        require(module not in active, "candidate import cycle: " + module)
        if module in complete:
            return
        active.add(module)
        for dependency in dependencies[module]:
            visit(dependency)
        active.remove(module)
        complete.add(module)
        ordered.append(module)

    for module in sorted(required):
        visit(module)
    return {"status": "SOURCE_IMPORT_PLAN_NOT_DEPENDENCY_AUDIT",
            "requested_modules": sorted(requested),
            "support_modules": sorted(required - requested),
            "ordered_modules": ordered,
            "registered_dependencies": dependencies,
            "fixture_candidate_prerequisites": fixture_prerequisites,
            "module_bindings": {module: registered[module] for module in ordered}}


def consumer(rows, helper):
    fixtures = sorted({row["fixture_module"] for row in rows})
    candidates = sorted({row["module"] for row in rows})
    text = "import Lean\n" + "".join("import " + name + "\n" for name in fixtures + candidates)
    text += "\n/- Generated comparison source only; no qualification is implied. -/\n"
    text += helper.BINDER_HELPER
    for row in rows:
        text += "\nexample : " + row["expected"] + " := @" + row["root"] + "\n"
        text += helper.exact_probe(row["root"], row["expected"])
        text += "\n#print axioms " + row["root"] + "\n"
    return text


def control_sources(helper):
    header = "import Lean\n" + helper.BINDER_HELPER + """
namespace R2ProbeControl
def Expected : Prop := ∀ P : Prop, P → P
def Wrong : Prop := ∀ P : Prop, P → False
def Extra : Prop := True → Expected
def Implicit : Prop := ∀ {P : Prop}, P → P
theorem actual (P : Prop) (h : P) : P := h
universe u
theorem polymorphic (α : Type u) (x : α) : x = x := rfl
end R2ProbeControl
"""
    result = {}
    for suffix, expected, root, diagnostic in (
            ("Positive", "Expected", "actual", None),
            ("WrongProposition", "Wrong", "actual", helper.TYPE_FAILURE),
            ("ExtraHypothesis", "Extra", "actual", helper.TYPE_FAILURE),
            ("ImplicitBinder", "Implicit", "actual", helper.BINDER_FAILURE),
            ("UniverseArity", "Expected", "polymorphic", "M27 rigid universe arity mismatch")):
        source = header + helper.exact_probe("R2ProbeControl." + root,
                                             "R2ProbeControl." + expected)
        if diagnostic is None:
            source += "\n#print axioms R2ProbeControl.actual\n"
        result[suffix] = (source, diagnostic)
    return result


def generate(record, registry_path, repo, out, selected):
    require(selected and len(selected) == len(set(selected))
            and set(selected) <= set(record["scopes"]), "unknown, empty or repeated scope")
    require(not out.exists(), "output must be a new directory")
    require(out != repo and repo not in out.parents, "generated evidence must be outside repository")
    validate_registry(record, repo)
    helper = load_comparator(repo)
    rows = [r for r in record["roots"] if r["scope"] in selected]
    build_plan = candidate_build_plan(record, repo, rows)
    fixture_paths = {r["fixture"] for r in rows}
    out.mkdir(parents=True)
    files = {}

    def write(relative, data, **metadata):
        target = out / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(data)
        files[relative] = {"sha256": digest(data), "size": len(data), **metadata}

    fixtures = []
    for item in record["fixtures"]:
        if item["path"] not in fixture_paths:
            continue
        relative = "source/" + item["module"].replace(".", "/") + ".lean"
        write(relative, validate_binding(repo, item["path"], item["sha256"], item["blob"]),
              role="independent_expected_source", original_path=item["path"], module=item["module"])
        fixtures.append(item["module"])
    probes = []
    for scope in selected:
        members = [r for r in rows if r["scope"] == scope]
        module = "R2Probe.Check" + module_stem(scope)
        relative = "source/" + module.replace(".", "/") + ".lean"
        write(relative, consumer(members, helper).encode(), role="exact_type_binder_axiom_consumer",
              scope=scope, roots=[r["root"] for r in members], expected_exit=0,
              exact_type_marker=helper.TYPE_MARKER, binder_marker=helper.BINDER_MARKER,
              status="NOT_RUN")
        probes.append(module)
    controls = []
    for suffix, (text, diagnostic) in control_sources(helper).items():
        module = "R2Probe.Control" + suffix
        relative = "source/" + module.replace(".", "/") + ".lean"
        write(relative, text.encode(), role="comparator_control", expected_exit=0 if diagnostic is None else "nonzero",
              required_rejection_marker=diagnostic, status="NOT_RUN")
        controls.append(module)
    manifest = {
        "schema": "STEP4_R2_GENERATED_PROBE_SOURCE_V1",
        "registry_sha256": digest(registry_path.read_bytes()),
        "repository_head": subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip(),
        "repository_tree": subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD^{tree}"], text=True).strip(),
        "working_source_note": "Every selected source and literal fixture was matched to its registry hash. The Git head/tree identify the checkout and do not certify its full working tree.",
        "scopes": selected, "root_count": len(rows),
        "roots": [{key: row[key] for key in ("id", "root", "module", "source", "source_sha256", "expected", "fixture_module", "scope", "kind")} for row in rows],
        "compilation_order": {"1_independent_expected_modules": fixtures,
                              "2_candidate_modules": build_plan["ordered_modules"],
                              "3_positive_then_negative_comparator_controls": controls,
                              "4_exact_type_binder_axiom_consumers": probes},
        "candidate_build_plan": build_plan,
        "compiler": record["compiler"], "allowed_axioms": record["allowed_axioms"],
        "files": files, "generation_status": "SOURCE_GENERATED_NOT_ELABORATED",
        "stock_checks": 0, "proof_acceptance": False, "independent_supplier_admitted": False,
        "composed_qualification": "NOT_RUN", "dependency_closure": "NOT_RUN",
        "fresh_repeat": "NOT_RUN", "independent_dependency_rebuild": "NOT_RUN", "alternate_checker": "NOT_RUN",
        "claim_status": CLAIMS,
    }
    (out / "probe-source-manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return manifest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, default=HERE / "SUPPLEMENTAL_ROOTS.json")
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--scope", action="append", default=[])
    parser.add_argument("--list-scopes", action="store_true")
    args = parser.parse_args(argv)
    repo, registry_path = args.repo.resolve(), args.registry.resolve()
    record = validate_registry(json.loads(registry_path.read_text()), repo)
    if args.list_scopes:
        print(json.dumps({name: {"roots": len(row["root_ids"]),
                                "execution_class": row["execution_class"]}
                          for name, row in record["scopes"].items()}, indent=2))
        return 0
    require(args.out is not None, "--out is required unless --list-scopes is used")
    manifest = generate(record, registry_path, repo, args.out.resolve(),
                        args.scope or sorted(record["scopes"]))
    print(json.dumps({"output": str(args.out.resolve()), "scopes": manifest["scopes"],
                      "root_count": manifest["root_count"], "status": manifest["generation_status"],
                      "proof_acceptance": False}))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, json.JSONDecodeError) as error:
        print("Round 2 probe generation rejected: " + str(error), file=sys.stderr)
        sys.exit(1)

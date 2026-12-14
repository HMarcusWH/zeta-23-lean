#!/usr/bin/env python3
"""DRAFT exact-head qualification of the 49 original PR340 research theorems.

The inherited native execution, runtime, closure, checker and repeat gates are
reused unchanged. This adapter supplies a separately versioned, frozen scope;
it never adds to or replaces the 186 original PR333 contract units.
"""

import argparse
from hashlib import sha1, sha256
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CATALOG = HERE / "PR340_RESEARCH_ROOTS.json"
CATALOG_PATH = "verification/step4-pr340/PR340_RESEARCH_ROOTS.json"
CATALOG_SHA256 = "2599ce8564a3713efc16a50b7337cb64e1610bbb0332eaebfb3c81678da8440f"
SCHEMA = "PR340_NATIVE_RESEARCH_SCOPE_V1"
RESEARCH = "22f55b2e145b5b2c665d023a842163ef700ed67e"
BASE = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
COMPOSITION_POLICY = "research/RHRC/integration/documentation_combined/STEP4_RESEARCH_COMPOSITION_SCOPE.json"
COMPOSITION_POLICIES = {
    "RHRC_STEP4_RESEARCH_COMPOSITION_V1": COMPOSITION_POLICY,
    "RHRC_STEP4_RESEARCH_COMPOSITION_V2":
        "research/RHRC/integration/documentation_combined/STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json",
}
PREVIOUS_COMPOSITION = "da429f767bc4bad8d815f7aed2b85982ad15f237"
PREVIOUS_COMPOSITION_POLICY = "7a60a3275f61e05d31e39c06290c88cf417c151cedba36b29eaf84141d5d8f67"
SCOPES = ("pr340-local-scale", "pr340-reciprocal-blocks", "pr340-scalar-dual")
COUNTS = dict(zip(SCOPES, (13, 19, 17)))
PARTITIONS = tuple(f"{scope}-part-{index}" for scope in SCOPES
                   for index in range((COUNTS[scope] + 5) // 6))
EXECUTION_SCOPES = SCOPES + PARTITIONS
ORIGINAL_CONTRACTS = "verification/step4-pr333/CONTRACTS.json"
SOURCE_IMPORTS = {
    "pr340-local-scale": (
        (True, "Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp"),
        (True, "Mathlib.Analysis.Calculus.DSlope"), (True, "Mathlib.Analysis.SpecificLimits.Basic"),
        (True, "Mathlib.Data.Nat.Sqrt"), (False, "Mathlib.Tactic.Linarith")),
    "pr340-reciprocal-blocks": (
        (True, "Mathlib.Analysis.Complex.Norm"), (True, "Mathlib.Analysis.SpecialFunctions.Log.Basic"),
        (True, "Mathlib.Analysis.SpecificLimits.Basic"), (False, "Mathlib.Tactic.Linarith"),
        (False, "Mathlib.Tactic.Ring"), (False, "Mathlib.Tactic.Positivity"),
        (False, "Mathlib.Tactic.NormNum")),
    "pr340-scalar-dual": (
        (True, "Mathlib.Analysis.InnerProductSpace.Adjoint"), (True, "Mathlib.Data.Finset.Card"),
        (True, "Mathlib.Data.Fintype.Card"), (True, "Mathlib.Data.Nat.Sqrt"),
        (False, "Mathlib.Tactic.Linarith"), (False, "Mathlib.Tactic.Ring")),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(raw):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "Duplicate research scope field")
        return dict(pairs)
    return json.loads(raw, object_pairs_hook=unique)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def blob(raw):
    return sha1(b"blob %d\0" % len(raw) + raw).hexdigest()


def composition_policy_path(report):
    epoch = report.get("composition_source_epoch")
    require(isinstance(epoch, str) and epoch in COMPOSITION_POLICIES,
            "Unknown authenticated research composition epoch")
    return COMPOSITION_POLICIES[epoch]


def composition_record(report, raw, head, tree):
    composition_policy_path(report)
    epoch = report["composition_source_epoch"]
    require(report.get("checked_commit") == head and report.get("checked_tree") == tree,
            "Research source is outside the complete authenticated composition")
    composition = read(raw)
    require(composition.get("schema") == epoch and composition.get("research") == RESEARCH
            and report.get("composition_research") == RESEARCH
            and report.get("composition_repaired") == composition.get("repaired")
            and isinstance(composition.get("repaired"), str)
            and re.fullmatch(r"[0-9a-f]{40}", composition["repaired"])
            and composition["repaired"] not in {"0" * 40, BASE, RESEARCH}
            and all(composition.get(key) is False for key in (
                "proof_acceptance", "step4_proof_acceptance", "independent_approval", "canonical_admission")),
            "Research source is not an authenticated nonaccepting composition")
    authored = composition.get("authored")
    require(isinstance(authored, str) and re.fullmatch(r"[0-9a-f]{40}", authored)
            and authored != "0" * 40, "Research authored fixture epoch differs")
    require(report.get("composition_authored") == authored
            and report.get("path_policy") == sha256(raw).hexdigest(),
            "Research composition policy differs from complete source inspection")
    if epoch == "RHRC_STEP4_RESEARCH_COMPOSITION_V2":
        require(composition.get("previous") == PREVIOUS_COMPOSITION
                and composition.get("previous_policy_sha256") == PREVIOUS_COMPOSITION_POLICY
                and report.get("composition_predecessor") == PREVIOUS_COMPOSITION
                and report.get("composition_predecessor_path_policy") == PREVIOUS_COMPOSITION_POLICY
                and isinstance(report.get("composition_seal_commit"), str)
                and re.fullmatch(r"[0-9a-f]{40}", report["composition_seal_commit"])
                and report["composition_seal_commit"] != "0" * 40,
                "V2 research composition lost its preserved predecessor or separate seal")
    return composition


def validate_catalog(data):
    require(data["schema"] == "PR340_NATIVE_RESEARCH_ROOTS_V1"
            and data["research_head"] == RESEARCH
            and data["research_tree"] == "ca887788558d32af451a8340f8c53c139eb5de67"
            and data["lean"] == "leanprover/lean4:v4.33.0-rc2"
            and data["mathlib"] == "51e6992efd06126df61a496bebf8f49482a4e129",
            "Research scope source or compiler epoch differs")
    require(data["root_denominator"] == len(data["rows"]) == 49
            and len({row["root"] for row in data["rows"]}) == 49,
            "Research theorem denominator differs")
    require(data["original_pr333_contract_units"] == 186
            and data["original_pr333_contracts_modified"] is False
            and data["proof_acceptance"] is False and data["supplier_promotions"] == 0,
            "Research scope attempts original-contract change or admission")
    require(len(data["modules"]) == 3 and {m["scope"] for m in data["modules"]} == set(SCOPES),
            "Research module denominator differs")
    require(data["rows"] == sorted(data["rows"], key=lambda row: row["root"]),
            "Research root ordering differs")
    for spec in data["modules"]:
        rows = [row for row in data["rows"] if row["scope"] == spec["scope"]]
        require(len(rows) == spec["theorem_count"] == COUNTS[spec["scope"]],
                "Per-module theorem denominator differs")
        require(all(row["file"] == spec["path"]
                    and row["expected_file"] == spec["fixture"]["name"]
                    and row["expected"].startswith(spec["fixture"]["name"] + ".E_")
                    and row["unit_id"] is None for row in rows),
                "A research theorem changes its module, expectation or original unit membership")
    return data


def load_catalog():
    raw = CATALOG.read_bytes()
    require(sha256(raw).hexdigest() == CATALOG_SHA256, "Research root catalog changed")
    return validate_catalog(read(raw))


def authenticate_fixture(raw, expected):
    require(blob(raw) == expected["blob"] and sha256(raw).hexdigest() == expected["sha256"],
            "Frozen research expected-type fixture changed")


def rows_for(data, scope):
    require(scope in EXECUTION_SCOPES, "Unknown research execution scope")
    parent = scope.split("-part-")[0]
    rows = [row for row in data["rows"] if row["scope"] == parent]
    if scope in PARTITIONS:
        index = int(scope.rsplit("-", 1)[1])
        rows = rows[index * 6:(index + 1) * 6]
        require(0 < len(rows) <= 6, "Research alternate partition census differs")
    return rows


def stock_gate(result):
    require(result.get("schema") == SCHEMA + "_REPEAT" and result.get("scope") in SCOPES
            and result.get("repeat") == "PASS_INDEPENDENT_DEPENDENCY_REBUILD"
            and result.get("runtime_authentication") == "PASS_BOTH"
            and result.get("qualification") == "PARTIAL_EVIDENCE_COMPARISON_ONLY"
            and result.get("proof_acceptance") is False
            and result.get("supplier_promotions") == 0,
            "Stock research qualification needs both complete fresh authenticated rebuilds")
    return {**result, "qualification": "PASS_STOCK_TYPE_AXIOM_CLOSURE_RUNTIME_ONLY",
            "alternate_campaign": "REQUIRES_ALL_SEPARATE_PARTITIONS"}


def authenticate_imports(source, scope):
    actual = []
    for line in source.decode("utf-8").splitlines():
        match = re.fullmatch(r"\s*(public\s+)?import\s+([A-Za-z0-9_.]+)\s*", line)
        if match:
            actual.append((match[1] is not None, match[2]))
    require(tuple(actual) == SOURCE_IMPORTS[scope], "Research direct/public import census differs")
    return [{"public": public, "module": module} for public, module in actual]


def own_module_origins(graph, rows):
    allowed = {row["file"].removesuffix(".lean").replace("/", ".") for row in rows}
    for line in Path(graph).read_text().splitlines():
        row = read(line)
        if "schema" not in row and row["module"].startswith(("Zeta23.", "Zeta23Arithmetic.")):
            require(row["module"] in allowed, "Research closure includes another project module")
    return sorted(allowed)


def load_native(repo):
    directory = repo / "verification/step4-pr333/integration-20261209/native"
    sys.path[:0] = [str(directory), str(repo)]
    spec = importlib.util.spec_from_file_location("pr340_inherited_native_qualify", directory / "qualify.py")
    native = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(native)
    return native


class ResearchScope:
    def __init__(self, repo, native):
        self.repo, self.native = repo.resolve(), native
        self.catalog = load_catalog()
        self.original_bind = native.bind_repo
        self.original_audit = native.audit_graph

    def audit_graph(self, graph, rows):
        result = self.original_audit(graph, rows)
        result["research_project_module_allowlist"] = own_module_origins(graph, rows)
        return result

    def bind_repo(self, repo, scope):
        repo = repo.resolve()
        require(repo == self.repo and scope in EXECUTION_SCOPES, "Unexpected research checkout or scope")
        # Reuse the unchanged original frozen-fixture/ancestry checks. Its rows
        # remain separate and are never replaced in the original native driver.
        original = self.original_bind(repo, "mandatory")
        head, tree = original["head"], original["tree"]
        from research.RHRC.integration.documentation_combined.merge_all_scope import validate_descendant
        source_gate = validate_descendant(repo, require_clean=True)
        policy_path = composition_policy_path(source_gate)
        composition = composition_record(source_gate, (repo / policy_path).read_bytes(), head, tree)
        authored = composition["authored"]
        git(repo, "merge-base", "--is-ancestor", authored, head)
        git(repo, "merge-base", "--is-ancestor", RESEARCH, head)
        catalog_raw = (repo / CATALOG_PATH).read_bytes()
        require(catalog_raw == CATALOG.read_bytes()
                == git(repo, "show", authored + ":" + CATALOG_PATH)
                == git(repo, "show", head + ":" + CATALOG_PATH),
                "Research catalog is not the frozen authored source")
        contracts = (repo / ORIGINAL_CONTRACTS).read_bytes()
        require(contracts == git(repo, "show", BASE + ":" + ORIGINAL_CONTRACTS)
                == git(repo, "show", head + ":" + ORIGINAL_CONTRACTS),
                "Original PR333 contracts changed")
        sources = {}
        for module in self.catalog["modules"]:
            raw = (repo / module["path"]).read_bytes()
            require(blob(raw) == module["source_blob"]
                    and sha256(raw).hexdigest() == module["source_sha256"]
                    and raw == git(repo, "show", RESEARCH + ":" + module["path"])
                    == git(repo, "show", head + ":" + module["path"]),
                    "Original research Lean source changed")
            sources[module["path"]] = {"blob": module["source_blob"],
                                       "sha256": module["source_sha256"],
                                       "direct_imports": authenticate_imports(raw, module["scope"])}
        rows = rows_for(self.catalog, scope)
        selected = next(module for module in self.catalog["modules"] if module["scope"] == rows[0]["scope"])
        expected = selected["fixture"]
        raw = (repo / expected["path"]).read_bytes()
        authenticate_fixture(raw, expected)
        require(raw == git(repo, "show", authored + ":" + expected["path"])
                == git(repo, "show", head + ":" + expected["path"]),
                "Frozen research expected-type fixture changed")
        fixture = {**{k: expected[k] for k in ("path", "stage_path", "blob", "sha256")},
                   "commit": authored, "provenance": "REVIEWED_PR340_LITERAL_EXPECTED_TYPES"}
        return {"schema": SCHEMA, "head": head, "tree": tree, "scope": scope, "epoch": "host",
                "lean": self.catalog["lean"], "mathlib": self.catalog["mathlib"], "rows": rows,
                "fixtures": {expected["name"]: fixture},
                "source_modules": {selected["path"]: sources[selected["path"]]},
                "all_original_research_modules": sources, "root_denominator": len(rows),
                "unit_denominator": 0, "research_catalog_sha256": CATALOG_SHA256,
                "original_pr333_contract_units": 186,
                "original_pr333_contracts_sha256": sha256(contracts).hexdigest(),
                "contract_version": original["contract_version"],
                "legacy_disposition": original["legacy_disposition"],
                "claim": "RH_OPEN", "c1": "C1_OPEN", "step4": "STEP4_INDEPENDENT_SUPPLIER_OPEN",
                "proof_acceptance": False, "supplier_promotions": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("inventory", "prepare", "stock", "alternate", "compare", "verify", "verify-stock"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--scope", choices=EXECUTION_SCOPES)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--second", type=Path)
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--rebuild-dependencies", action="store_true")
    parser.add_argument("--runtime-receipt", type=Path)
    args = parser.parse_args()
    if args.mode == "inventory":
        print(json.dumps(load_catalog(), sort_keys=True, indent=2))
        return
    native = load_native(args.repo.resolve())
    adapter = ResearchScope(args.repo, native)
    native.bind_repo, native.audit_graph, native.SCHEMA = adapter.bind_repo, adapter.audit_graph, SCHEMA
    if args.mode in {"compare", "verify", "verify-stock"}:
        require(args.out and args.second and args.stage, "Comparison needs two retained directories and an output")
        if args.mode == "verify-stock":
            require(not args.stage.exists(), "Research stock report already exists")
            partial = args.stage.with_name(args.stage.name + ".comparison.json")
            result = stock_gate(native.compare(args.out, args.second, partial, args.repo, False))
            native.write(args.stage, result)
        else:
            if args.mode == "verify":
                require(read((args.out / "receipt.json").read_bytes())["scope"] in PARTITIONS,
                        "Full research checker campaign requires bounded partitions")
            result = native.compare(args.out, args.second, args.stage, args.repo, args.mode == "verify")
        print(json.dumps(result, sort_keys=True, indent=2))
    else:
        require(args.scope and args.stage and args.out, "Execution needs an exact scope, stage and evidence directory")
        require(args.mode != "alternate" or args.checker, "Alternate replay needs the pinned checker checkout")
        {"prepare": native.prepare, "stock": native.stock, "alternate": native.alternate}[args.mode](args)


if __name__ == "__main__":
    main()

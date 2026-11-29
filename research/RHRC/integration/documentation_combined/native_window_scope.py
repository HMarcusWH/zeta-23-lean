"""Authenticate the reviewed native-window successor without granting proof authority."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ...graph.views import reachability_view
from ...tools.lean_imports import import_modules
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require
from . import compact_window_scope as compact
from . import source_scope as combined

ORIGINAL_BASE = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
BASE = "944b8d2e5e4e22fadae74f5798e7313ea5352e2e"
BASE_TREE = "9ad839570a188708e7079a56dc230cc9a7116ede"
ANCHOR = "bc227ee227b2dba300665dc6770f82ed81226af7"
SCHEMA = "RHRC_NATIVE_WINDOW_SOURCE_INSPECTION_V1"
CLASSES = compact.CLASSES
SEMANTICS = compact.SEMANTICS
VERIFICATION = "verification/native-three-proof/"
LOCK = VERIFICATION + "SOURCE_LOCK.json"
VALIDATOR = combined.PREFIX + "native_window_scope.py"
TEST = combined.PREFIX + "test_native_window_scope.py"
COMPACT_WORKFLOW = ".github/workflows/compact-window-review.yml"
WORKFLOWS = {
    ".github/actions/native-three-proof-stage/action.yml",
    ".github/workflows/native-three-proof-frontier.yml",
    ".github/workflows/native-three-proof-review.yml",
}
ADDED = {VALIDATOR, TEST}
EDITED = {
    combined.CLI, combined.WORKFLOW, COMPACT_WORKFLOW, CLASSES, SEMANTICS,
    "Zeta23/OPICATerminal/PowerDetectorSupply.lean",
}
RESTORED_ZERO_CONVERSION = "Zeta23/ExceptionalZero/RHTerminalConfigAttempt.lean"

MATH_ROLES = {
    "Zeta23/ExceptionalZero/NontrivialZeroConversion.lean": "NATIVE_STOCK_ZERO_CONVERSION_SOURCE",
    "Zeta23/OPICATerminal/Analytic/LiteralRampBound/AbelNormalization.lean": "NATIVE_LITERAL_WINDOW_ABEL_NORMALIZATION",
    "Zeta23/OPICATerminal/Analytic/LiteralRampBound/DisplacementBound.lean": "NATIVE_LITERAL_WINDOW_DISPLACEMENT_BOUND",
    "Zeta23/OPICATerminal/Analytic/LiteralRampBound/ExplicitFormula.lean": "NATIVE_LITERAL_WINDOW_EXPLICIT_FORMULA",
    "Zeta23/OPICATerminal/Analytic/LiteralRampBound/ExponentialTest.lean": "NATIVE_LITERAL_WINDOW_EXPONENTIAL_TEST",
    "Zeta23/OPICATerminal/Analytic/PositiveEnergyWindow.lean": "NATIVE_POSITIVE_ENERGY_WINDOW_TRANSFER",
    "Zeta23/OPICATerminal/Analytic/Weighted/PolarToPoleData.lean": "NATIVE_WEIGHTED_SOURCE_POLE_TRANSFER",
    "Zeta23/OPICATerminal/Analytic/Weighted/PrimeErrorSource.lean": "NATIVE_WEIGHTED_PRIME_ERROR_SOURCE",
    "Zeta23/OPICATerminal/Analytic/Weighted/WeightedArithmeticUpper.lean": "NATIVE_WEIGHTED_ARITHMETIC_UPPER_SOURCE",
    "Zeta23/OPICATerminal/Analytic/Weighted/WeightedGrowth.lean": "NATIVE_WEIGHTED_ENERGY_GROWTH_SOURCE",
    "Zeta23/OPICATerminal/Analytic/Weighted/WeightedPoleData.lean": "NATIVE_WEIGHTED_ENERGY_POLE_DATA",
    "Zeta23/OPICATerminal/DisplacementCore.lean": "NATIVE_ZERO_DISPLACEMENT_SOURCE",
    "Zeta23/RHReference/NativeDirect/RateTransfer.lean": "NATIVE_WEIGHTED_TO_LITERAL_RATE_TRANSFER",
    "Zeta23/RHReference/NativeDirect/WindowSupply.lean": "NATIVE_COMPLETE_LITERAL_WINDOW_SUPPLIER_SOURCE",
    "Zeta23/RHReference/NativeDirectDisplacementAdapter.lean": "NATIVE_WINDOW_DISPLACEMENT_TERMINAL_SOURCE",
    "Zeta23/RHReference/NativeDirectWindowAdapter.lean": "NATIVE_WINDOW_SPECTRAL_TERMINAL_SOURCE",
    "Zeta23/RHReference/NativeWeightedDisplacementAdapter.lean": "NATIVE_WEIGHTED_DISPLACEMENT_BENCHMARK_SOURCE",
    "Zeta23/Statement/DisplacementBasics.lean": "NATIVE_DISPLACEMENT_STATEMENT_SUPPORT",
}


def exact_rules(added):
    groups = (
        ("mathematics", set(MATH_ROLES), "LEAN_SOURCE", "AUXILIARY_FORMALIZATION"),
        ("checker_inputs", {p for p in added if p.startswith(VERIFICATION) and p.endswith(".lean")},
         "RESEARCH_FIXTURE", "AUDIT_ONLY"),
        ("tools", ADDED | {p for p in added if p.startswith(VERIFICATION) and
                            p.endswith((".py", ".sh"))}, "RESEARCH_EXECUTABLE", "AUDIT_ONLY"),
        ("manifests", {p for p in added if p.startswith(VERIFICATION) and p.endswith(".json")},
         "EXTERNAL_SOURCE_MANIFEST", "AUDIT_ONLY"),
        ("documentation", {VERIFICATION + "README.md"}, "DOCUMENTATION", "AUDIT_ONLY"),
        ("workflow", WORKFLOWS, "CI_WORKFLOW", "AUDIT_ONLY"),
    )
    require(set().union(*(paths for _, paths, _, _ in groups)) == added,
            "Native-window file dispositions do not cover the exact additions")
    return [{"id": "native_window_" + name,
             "pattern": r"\A(?:" + "|".join(re.escape(p) for p in sorted(paths)) + r")\Z",
             "file_class": file_class, "trust_zone": trust_zone}
            for name, paths, file_class, trust_zone in groups]


def expected_classification(repo, added):
    old_classes = load_bytes(git(repo, "show", BASE + ":" + CLASSES))
    old_semantics = load_bytes(git(repo, "show", BASE + ":" + SEMANTICS))
    def module_roles(paths):
        return {path.removesuffix(".lean").replace("/", "."): MATH_ROLES[path]
                for path in sorted(paths)}

    classes = {**old_classes, "rules": exact_rules(added) + old_classes["rules"]}
    roles = module_roles(MATH_ROLES)
    key = "standalone_module_roles"
    require(not roles.keys() & (old_semantics[key].keys() | old_semantics["reachable_module_roles"].keys()),
            "Native module has a duplicate role")
    semantics = {**old_semantics, key: {**old_semantics[key], **roles}}
    return classes, semantics


def baseline(repo):
    require(combined.value(repo, "rev-parse", BASE + "^{tree}") == BASE_TREE,
            "Unexpected compact-window base tree")
    base = tree(repo, BASE)
    strict_base, active, archive = compact.baseline(repo)
    raw = git(repo, "show", BASE + ":" + compact.POLICY)
    require(sha256(raw).hexdigest() == compact.POLICY_SHA256, "Pinned compact scope changed")
    policy = load_bytes(raw)
    compact.classify(strict_base, base, active, policy)
    require(combined.historical.round6.validator_template_hash(
        git(repo, "show", BASE + ":" + compact.VALIDATOR), compact.POLICY_SHA256)
        == policy["validator_template_sha256"], "Pinned compact validator changed")
    git(repo, "merge-base", "--is-ancestor", ORIGINAL_BASE, ANCHOR)
    git(repo, "merge-base", "--is-ancestor", ORIGINAL_BASE, BASE)
    return base, tree(repo, ORIGINAL_BASE), tree(repo, ANCHOR), active, archive


def classify(base, original_base, original, current, active):
    added = (original.keys() - original_base.keys()) | ADDED
    edited = {p for p in original.keys() & original_base.keys()
              if original[p] != original_base[p]} | EDITED
    # Restoring the original theorem module keeps the frozen compiler dependency
    # receipt tied to the actual declaration origins.
    historical = original_base.get(RESTORED_ZERO_CONVERSION)
    require(historical is not None and historical == base.get(RESTORED_ZERO_CONVERSION)
            == current.get(RESTORED_ZERO_CONVERSION),
            "Historical zero-conversion source must retain its original blob")
    edited.discard(RESTORED_ZERO_CONVERSION)
    require(active.isdisjoint(added | edited), "Native authored scope overlaps generated products")
    require(current.keys() == base.keys() | added,
            "Missing, extra, deleted or renamed native-window source path")
    changed = {p for p in base if current[p] != base[p]}
    require(changed - active == edited,
            "Unexpected native authored source delta: " + repr(sorted((changed - active) ^ edited)))
    require(all(current[p][:2] == combined.REGULAR for p in added | changed),
            "Native-window source mode or object kind differs")
    return {"added": sorted(added), "edited": sorted(edited),
            "generated": sorted(changed & active), "deleted": []}


def validate_descendant(repo=combined.REPO, *, require_clean=False):
    repo = combined.unlinked(repo).resolve()
    head = combined.value(repo, "rev-parse", "HEAD")
    git(repo, "merge-base", "--is-ancestor", ANCHOR, head)
    git(repo, "merge-base", "--is-ancestor", BASE, head)
    base, original_base, original, active, archive = baseline(repo)
    current = tree(repo, head)
    delta = classify(base, original_base, original, current, active)
    combined.historical.check_worktree(repo, current)
    protected = ("Zeta23/", "Zeta23Arithmetic/", "verification/", "research/", ".github/", "docs/examples/")
    for raw_path in git(repo, "ls-files", "-z", "--others", "--ignored", "--exclude-standard").split(b"\0"):
        path = raw_path.decode()
        require(not (path.startswith(protected) and
                     path.endswith((".lean", ".lean.in", ".py", ".sh", ".yml", ".yaml"))),
                "Ignored source or executable provider: " + path)
    combined.validate_workflow_migration(repo)
    subprocess.run([sys.executable, "-B", VERIFICATION + "source_policy.py", head],
                   cwd=repo, check=True, stdout=subprocess.PIPE,
                   env={**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1"})
    require(head == combined.value(repo, "rev-parse", "HEAD"), "HEAD changed during native inspection")
    if require_clean:
        require(not git(repo, "status", "--porcelain", "--untracked-files=all"),
                "Checkout changed during native-window inspection")
    return {
        "schema": SCHEMA, "status": "PASS_SOURCE_SCOPE_ONLY", "checked_commit": head,
        "checked_tree": combined.value(repo, "rev-parse", head + "^{tree}"),
        "base": BASE, "base_tree": BASE_TREE,
        "path_policy": sha256(git(repo, "cat-file", "blob", current[LOCK][2])).hexdigest(),
        "manifest_sha256": sha256(git(repo, "cat-file", "blob", current[combined.MANIFEST][2])).hexdigest(),
        "delta": delta, "paper_archive": archive, "canonical_product_count": len(active),
        "unchanged_historical_product_count": 4,
        "generated_freshness": "SEPARATE_CANONICAL_CHECK_REQUIRED",
        "current_compiler_accepted": False, "full_round4_accepted": False,
        "proof_acceptance": False, "independent_approval": False, "canonical_admission": False,
        "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
    }


def check_classification(repo=combined.REPO):
    repo = Path(repo)
    source = validate_descendant(repo, require_clean=True)
    classes, semantics = expected_classification(repo, set(source["delta"]["added"]))
    require(load_bytes((repo / CLASSES).read_bytes()) == classes,
            "Exact native-window file classes or historical rules differ")
    require(load_bytes((repo / SEMANTICS).read_bytes()) == semantics,
            "Exact native-window module roles or historical roles differ")
    rules = [(re.compile(r["pattern"]), r["file_class"]) for r in classes["rules"]]
    modules = {}
    for path in tree(repo, source["checked_commit"]):
        file_class = next((kind for pattern, kind in rules if pattern.search(path)), None)
        require(file_class is not None and file_class != classes["unknown_class"],
                "Unclassified tracked path: " + path)
        if file_class in ("LEAN_ROOT", "LEAN_SOURCE"):
            require(path == "Zeta23.lean" or path.startswith(("Zeta23/", "Zeta23Arithmetic/", "comparator/")),
                    "Unexpected local module root: " + path)
            name = path.removeprefix("comparator/").removesuffix(".lean").replace("/", ".")
            require(name not in modules, "Duplicate local Lean module: " + name)
            modules[name] = path
    imports = {name: import_modules((repo / path).read_text(encoding="utf-8"))
               for name, path in modules.items()}
    comparators = [name for name, path in modules.items()
                   if path.startswith("comparator/") and path.count("/") == 1]
    standalone = set(reachability_view(imports, comparators)["standalone_or_auxiliary"])
    require(standalone == semantics["standalone_module_roles"].keys(),
            "Standalone census differs from exact historical and native-window roles")
    require(set(semantics["reachable_module_roles"]) <= modules.keys() - standalone,
            "A configured reachable Lean module is not reachable")
    return {"schema": SCHEMA, "classification": "PASS", "new_paths": len(source["delta"]["added"]),
            "new_mathematics_modules": len(MATH_ROLES), "terminal_claim": "RH_OPEN"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument("--check", action="store_true")
    actions.add_argument("--check-classification", action="store_true")
    args = parser.parse_args()
    result = check_classification() if args.check_classification else validate_descendant(require_clean=True)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

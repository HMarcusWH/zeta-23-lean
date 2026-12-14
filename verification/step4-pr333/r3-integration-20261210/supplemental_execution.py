"""Schedule fresh supplemental proofs for an authenticated canonical-only child.

Changed campaign markers retain the frozen supplemental.py planner. This
adapter adds only the unchanged-marker case after a sealed PR333 source has
received its generated products. Prior proof receipts are never transferred.
"""

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

import supplemental as frozen

sys.path.insert(0, str(frozen.REPO))
from research.RHRC.integration.documentation_combined import merge_all_scope as source
from research.RHRC.integration.documentation_combined import step4_repair_scope as repair
from research.RHRC.integration.documentation_combined import step4_repair_scope_v2 as repair_v2


SCHEMA = "PR333_CANONICAL_CHILD_SUPPLEMENTAL_ACTIVATION_V1"
CANONICAL_INVENTORY_SHA256 = "021b32e3065fb42cb2fd095bdba6fa87c08068cdeaa5ad788e5a91484a3a78ce"
MARKER = frozen.ACTIVATION.relative_to(frozen.REPO).as_posix()
REGULAR = ("100644", "blob")
POLICY_FIELDS = (
    "schema", "status", "path_policy", "step4_source_epoch", "step4_predecessor", "step4_stack",
    "repair_source_epoch", "repair_predecessor", "repair_predecessor_path_policy", "repair_authored",
    "canonical_product_count", "preserved_matching_registered_shards",
)
FALSE_FIELDS = ("proof_acceptance", "step4_proof_acceptance", "current_compiler_accepted",
                "independent_approval", "canonical_admission")


def require(condition, message):
    if not condition:
        raise ValueError("CANONICAL_SUPPLEMENTAL: " + message)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def ancestor(repo, before, after):
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo),
                             "merge-base", "--is-ancestor", before, after], capture_output=True)
    require(result.returncode in (0, 1), "ancestry is unavailable")
    return result.returncode == 0


def digest(value):
    return sha256((json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()).hexdigest()


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def repair_policy(report):
    """Select only a registered source epoch with its exact predecessor binding."""
    policies = {repair.SCHEMA: repair, repair_v2.SCHEMA: repair_v2}
    epoch = report.get("repair_source_epoch")
    require(isinstance(epoch, str) and epoch in policies, "unknown repair source epoch")
    policy = policies[epoch]
    require(report.get("repair_predecessor") == policy.BASE
            and report.get("repair_predecessor_path_policy") == policy.BASE_POLICY,
            "repair source epoch has a different predecessor binding")
    return policy


def policy_identity(report):
    require(all(key in report for key in (*POLICY_FIELDS, *FALSE_FIELDS, "RH", "C1", "Step4")),
            "source policy report is incomplete")
    repair_policy(report)
    require(report["schema"] == source.SCHEMA and report["status"] == "PASS_SOURCE_SCOPE_ONLY"
            and report["canonical_product_count"] == 77
            and report["preserved_matching_registered_shards"] == 16
            and isinstance(report["repair_authored"], str)
            and frozen.COMMIT.fullmatch(report["repair_authored"])
            and isinstance(report["path_policy"], str)
            and re.fullmatch(r"[0-9a-f]{64}", report["path_policy"])
            and all(report[key] is False for key in FALSE_FIELDS)
            and all(report[key] == "OPEN" for key in ("RH", "C1", "Step4")),
            "source policy identity or scientific disposition differs")
    return {key: report[key] for key in POLICY_FIELDS}


def full_campaign(repo):
    """Derive all 59 scopes and 174 roots from the unchanged checked registries."""
    r2 = frozen.r2_successor_registry(repo)
    donor = frozen.donor_registry(repo)
    central = [(frozen.central_registry(schema, repo)[1], values[1])
               for schema, values in frozen.CENTRAL.items()]
    groups = [([(r2, frozen.R2_SUCCESSOR_SHA256)], (15, 61)),
              ([(donor, frozen.REGISTRY_SHA256)], (35, 90)), (central, (9, 23))]
    scopes, roots, digests = {}, [], {}
    for records, counts in groups:
        require((sum(len(record["scopes"]) for record, _ in records),
                 sum(len(record["roots"]) for record, _ in records)) == counts,
                "frozen registry denominator differs")
        for record, registry_digest in records:
            for name, entry in record["scopes"].items():
                require(name not in scopes, "frozen registry scopes overlap")
                selected = [row for row in record["roots"] if row["scope"] == name]
                require([row["id"] for row in selected] == entry["root_ids"],
                        "frozen registry root order differs")
                scopes[name] = entry.get("execution_path", "EXISTING_SUPPLEMENTAL_DRIVER")
                digests[name] = registry_digest
                roots.extend(selected)
    require(len(scopes) == 59 and len(roots) == 174
            and all(len({row[field] for row in roots}) == 174 for field in ("id", "root", "expected")),
            "full supplemental scope/root census differs")
    return {"routes": scopes, "digests": digests, "root_count": len(roots)}


def canonical_plan(view, campaign):
    """Validate already inspected Git/source-policy facts before activating proofs."""
    head, previous = view["head"], view["previous"]
    require(frozen.COMMIT.fullmatch(head or "") and frozen.COMMIT.fullmatch(previous or "")
            and head != previous, "invalid current or previous head")
    require(view["parents"] == [previous] and view["previous_ancestor"] is True,
            "canonical child must have exactly the event predecessor as its sole parent")
    active, shards = set(view["active"]), source.REGISTERED_SHARDS
    require(len(active) == 77 and len(shards) == 16 and shards <= active
            and digest(sorted(active)) == CANONICAL_INVENTORY_SHA256,
            "canonical inventory differs from the frozen 77/16 boundary")
    mutable = active - shards
    require(len(mutable) == 61, "mutable canonical denominator differs")
    before, current = view["before"], view["current"]
    require(before.keys() == current.keys(), "canonical child changed the source inventory")
    changed = sorted(path for path in before if before[path] != current[path])
    require(changed and set(changed) <= mutable
            and all(tuple(before[path][:2]) == tuple(current[path][:2]) == REGULAR for path in changed),
            "child delta is empty, authored, protected, or changes object modes")
    current_report, previous_report = view["current_report"], view["previous_report"]
    require(current_report.get("checked_commit") == head
            and current_report.get("checked_tree") == view["tree"]
            and previous_report.get("checked_commit") == previous
            and previous_report.get("checked_tree") == view["previous_tree"],
            "source policy report belongs to a different commit/tree")
    policy = policy_identity(current_report)
    require(policy_identity(previous_report) == policy, "source policy or authored identity changed")
    marker = view["marker"]
    require(before.get(MARKER) == current.get(MARKER) == (*REGULAR, git_blob(marker)),
            "reviewed campaign marker is not unchanged committed source")
    marker_record = json.loads(marker)
    require(isinstance(marker_record, dict), "campaign marker is not a record")
    reviewed = marker_record.get("reviewed_predecessor")
    require(frozen.COMMIT.fullmatch(reviewed or "") and view["reviewed_ancestor"] is True,
            "campaign reviewed predecessor is not an ancestor of the previous source")
    selected = frozen.activation_scopes(marker_record, campaign["routes"], reviewed,
        schema=frozen.MIXED_ACTIVATION_SCHEMA, digest=frozen.MIXED_REGISTRY_DIGESTS)
    require(len(selected) == len(campaign["routes"]) == len(campaign["digests"]) == 59
            and campaign["root_count"] == 174
            and set(selected) == set(campaign["routes"]) == set(campaign["digests"]),
            "unchanged marker must select the exact full 59-scope/174-root campaign")
    return {
        "registry_sha256": frozen.MIXED_REGISTRY_DIGESTS,
        "registry_sha256_by_scope": {name: campaign["digests"][name] for name in selected},
        "scopes": selected, "campaign": frozen.MIXED_CAMPAIGN,
        "execution_routes": {name: campaign["routes"][name] for name in selected},
        "activation": {
            "schema": SCHEMA, "head": head, "tree": view["tree"],
            "previous_head": previous, "previous_tree": view["previous_tree"],
            "reviewed_predecessor": reviewed, "marker": MARKER,
            "marker_sha256": sha256(marker).hexdigest(), "source_policy": policy,
            "unchanged_source_inventory_sha256": digest({p: current[p] for p in sorted(current) if p not in mutable}),
            "changed_generated_paths": changed, "canonical_product_count": 77,
            "protected_shard_count": 16, "scope_count": 59, "root_count": 174,
            "fresh_execution_head": head, "prior_proof_receipts_reused": False,
            "campaign": frozen.MIXED_CAMPAIGN, "proof_acceptance": False,
        },
        "proof_acceptance": False,
    }


def matrix_plan(args):
    require(args.repo.resolve() == frozen.REPO, "run from the authenticated source checkout")
    require(frozen.COMMIT.fullmatch(args.head or "") and frozen.COMMIT.fullmatch(args.previous_head or "")
            and args.head != args.previous_head, "invalid current or previous head")
    report = source.validate_descendant(args.repo, require_clean=True)
    require(report["checked_commit"] == args.head, "source policy did not check the event head")
    with tempfile.TemporaryDirectory(prefix="supplemental-original-plan-") as temporary:
        inherited_args = SimpleNamespace(repo=args.repo, head=args.head, previous_head=args.previous_head,
                                         scope=None, out=Path(temporary) / "matrix.json")
        frozen.matrix_plan(inherited_args)
        inherited = json.loads(inherited_args.out.read_bytes())
    if inherited["scopes"] or not frozen.ACTIVATION.is_file():
        return inherited
    before, current = source.tree(args.repo, args.previous_head), source.tree(args.repo, args.head)
    _, active, _ = source.baseline(args.repo)
    changed = {path for path in before.keys() | current.keys() if before.get(path) != current.get(path)}
    if not changed or not changed <= active - source.REGISTERED_SHARDS:
        # A reviewed authored successor still needs its own changed marker.
        return inherited
    marker = frozen.ACTIVATION.read_bytes()
    marker_record = json.loads(marker)
    require(isinstance(marker_record, dict), "campaign marker is not a record")
    reviewed = marker_record.get("reviewed_predecessor")
    require(frozen.COMMIT.fullmatch(reviewed or ""), "invalid campaign reviewed predecessor")
    view = {
        "head": args.head, "previous": args.previous_head,
        "tree": report["checked_tree"],
        "previous_tree": git(args.repo, "rev-parse", args.previous_head + "^{tree}").decode().strip(),
        "parents": git(args.repo, "show", "-s", "--format=%P", args.head).decode().split(),
        "previous_ancestor": ancestor(args.repo, args.previous_head, args.head),
        "reviewed_ancestor": ancestor(args.repo, reviewed, args.previous_head),
        "active": active, "before": before, "current": current, "marker": marker,
        "current_report": report,
        "previous_report": repair_policy(report).inspect(args.repo, args.previous_head),
    }
    return canonical_plan(view, full_campaign(args.repo))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("matrix",))
    parser.add_argument("--repo", type=Path, default=frozen.REPO)
    parser.add_argument("--head", required=True)
    parser.add_argument("--previous-head", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.repo, args.out = args.repo.resolve(), args.out.resolve()
    require(args.out != args.repo and args.repo not in args.out.parents, "matrix output belongs outside source")
    result = matrix_plan(args)
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()

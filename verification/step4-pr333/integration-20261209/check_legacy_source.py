"""Authenticate the PR300 nonaccepting source obligation on explicit successors.

The immutable post299 validator continues to describe its historical source.
Current source is authenticated by the current dispatcher, then projected into
a separate compatibility receipt; it is never relabelled as a historical V3
inspection or as full Round4 acceptance.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO))
from research.RHRC.integration.opica_composition import cli, descendant as original
from research.RHRC.integration.opica_composition.canonical import (
    canonical_bytes, digest, load_bytes, require,
)
from research.RHRC.integration.opica_composition.post299 import descendant as post299

SCHEMA = "PR333_LEGACY_OPICA_SOURCE_COMPATIBILITY_V1"
LEGACY_SCHEMA = "OPICA5_POST299_SUCCESSOR_SOURCE_INSPECTION_V3"
INTEGRATED_SCHEMA = "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1"


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args],
        env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"})


def historical_contract(repo, head):
    require(git(repo, "rev-parse", post299.PARENT + "^{tree}").decode().strip() == post299.PARENT_TREE,
            "historical PR299 parent tree differs")
    git(repo, "merge-base", "--is-ancestor", post299.PARENT, head)
    raw = (repo / original.MANIFEST).read_bytes()
    require(raw == git(repo, "show", post299.PARENT + ":" + original.MANIFEST),
            "historical Round4 manifest changed")
    policy = original.policy_body(load_bytes(raw))
    require(digest(policy, domain="OPICA4_PATH_POLICY_V1") == original.AUDITED_PATH_POLICY,
            "historical Round4 path policy differs")
    original.validate_workflow_migration(repo)
    return {"parent": post299.PARENT, "parent_tree": post299.PARENT_TREE,
            "historical_v1_source_policy": original.AUDITED_PATH_POLICY,
            "manifest_sha256": hashlib.sha256(raw).hexdigest(),
            "historical_selector_migration": "PASS_UNCHANGED_ORIGINAL_REQUIREMENTS"}


def project_inspection(record):
    require(isinstance(record, dict) and record.get("schema") in {LEGACY_SCHEMA, INTEGRATED_SCHEMA},
            "unsupported legacy source compatibility schema")
    require(record.get("status") == "PASS_SOURCE_SCOPE_ONLY" and
            record.get("current_compiler_accepted") is False and
            record.get("full_round4_accepted") is False,
            "source inspection cannot promote compiler or Round4 acceptance")
    require(record.get("RH") == record.get("Step4") == "OPEN" and
            record.get("C1", "OPEN") == "OPEN", "scientific holds differ")
    for key, width in (("checked_commit", 40), ("checked_tree", 40), ("path_policy", 64),
                       ("manifest_sha256", 64)):
        require(isinstance(record.get(key), str) and
                re.fullmatch("[0-9a-f]{" + str(width) + "}", record[key]) is not None,
                "invalid source identity: " + key)
    if record["schema"] == LEGACY_SCHEMA:
        require(record.get("base") == post299.PARENT and record.get("base_tree") == post299.PARENT_TREE and
                record.get("historical_v1_source_policy") == original.AUDITED_PATH_POLICY and
                record.get("successor_human_review") == "PENDING",
                "historical V3 source obligation differs")
    else:
        require(record.get("C1") == "OPEN" and
                all(record.get(key) is False for key in (
                    "proof_acceptance", "independent_approval", "canonical_admission")) and
                record.get("generated_freshness") == "SEPARATE_CANONICAL_CHECK_REQUIRED",
                "integrated source must retain independent approval and canonical holds")
    require(record.get("successor_human_review", "PENDING") == "PENDING" and
            all(record.get(key, False) is False for key in (
                "proof_acceptance", "step4_proof_acceptance", "canonical_admission", "independent_approval")),
            "legacy compatibility cannot promote acceptance or human review")
    return {"schema": SCHEMA, "source_schema": record["schema"],
            "checked_commit": record["checked_commit"], "checked_tree": record["checked_tree"],
            "path_policy": record["path_policy"], "status": "PASS_SOURCE_SCOPE_COMPATIBILITY_ONLY",
            "source_inspection_sha256": hashlib.sha256(canonical_bytes(record)).hexdigest(),
            "current_compiler_accepted": False, "full_round4_accepted": False,
            "proof_acceptance": False, "canonical_admission": False, "independent_approval": False,
            "successor_human_review": "PENDING", "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"}


def verify_inspection(repo, record):
    repo = repo.resolve()
    # Never trust a file merely because it names a recognized schema. Re-run
    # the complete source policy and require the exact result for this checkout.
    current = cli.validate_descendant(repo, require_clean=True)
    require(canonical_bytes(record) == canonical_bytes(current),
            "source inspection differs from fresh current-source authentication")
    result = project_inspection(record)
    history = historical_contract(repo, record["checked_commit"])
    require(record["manifest_sha256"] == history["manifest_sha256"],
            "current inspection lost historical manifest binding")
    result["historical_contract"] = history
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--inspection", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    result = verify_inspection(args.repo, load_bytes(args.inspection.read_bytes()))
    output = cli.external(args.repo, args.out)
    require(not output.exists(), "legacy compatibility output must be new")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result) + b"\n")
    print("LEGACY_OPICA_SOURCE_COMPATIBILITY_PASS_REVIEW_PENDING")


if __name__ == "__main__":
    main()

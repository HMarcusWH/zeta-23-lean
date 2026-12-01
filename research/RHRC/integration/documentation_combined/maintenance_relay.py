"""Review-only relay for a same-run canonical artifact. No remote writes here."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from . import merge_all_scope as scope
from . import maintenance_scope as maintenance
from ..opica_composition.canonical import require


def main(artifact, head):
    repo, artifact = Path.cwd(), Path(artifact)
    require(re.fullmatch(r"[0-9a-f]{40}", head), "Invalid source identity")
    source = scope.validate_descendant(repo, require_clean=True)
    require(source["checked_commit"] == head and source.get("maintenance_base") == maintenance.BASE,
            "Not the exact maintenance checkout")
    from ..opica_round7_unified_compression.common import load
    receipt = load(artifact / "canonical-freshness.json")
    require(receipt["run_id"]==os.environ["GITHUB_RUN_ID"] and receipt["run_attempt"]==os.environ["GITHUB_RUN_ATTEMPT"],"mixed canonical run attempt")
    require((receipt["schema"], receipt["checked_commit"], receipt["checked_tree"], receipt["path_policy"])
            == ("INTEGRATED_PROOF_STACK_CANONICAL_FRESHNESS_V1", head, source["checked_tree"], source["path_policy"]),
            "Canonical receipt belongs to another source")
    require(receipt["candidate_regeneration"] == receipt["candidate_check"] == "PASS"
            and receipt["proof_acceptance"] is False, "Producer did not pass its scoped checks")
    original = scope.tree(repo, head)
    _, active, _ = scope.baseline(repo)
    require(receipt["active_product_count"] == len(active) == 77 and receipt["frozen_product_count"] == 4
            and set(receipt["generated_sha256"]) == active, "Canonical inventory differs")
    names = receipt["changed_generated_paths"]
    require(isinstance(names, list) and len(names) == len(set(names))
            and set(names) <= active - scope.REGISTERED_SHARDS, "Unexpected generated delta")
    patch = artifact / "generated-state.patch"
    digest_line = (artifact / "generated-state.patch.sha256").read_text().split()
    require(digest_line == [sha256(patch.read_bytes()).hexdigest(), "generated-state.patch"],
            "Patch digest differs")
    if names:
        require(receipt["current_head_freshness"] == "STALE_REVIEWED_PATCH_REQUIRED", "Wrong freshness label")
        scope.git(repo, "apply", "--index", "--check", str(patch.resolve()))
        scope.git(repo, "apply", "--index", str(patch.resolve()))
    else:
        require(receipt["current_head_freshness"] == "PASS" and patch.stat().st_size == 0,
                "Empty patch receipt differs")
    index_tree = scope.git(repo, "write-tree").decode().strip()
    changed = scope.generated_delta(original, scope.tree(repo, index_tree), active)
    require(changed == sorted(names), "Patch changes do not equal reported generated delta")
    require(not scope.git(repo, "diff", "--name-only", "-z")
            and not scope.git(repo, "ls-files", "--others", "--exclude-standard"),
            "Patch left unexpected worktree changes")
    for p, digest in receipt["generated_sha256"].items():
        require(sha256((repo / p).read_bytes()).hexdigest() == digest, "Generated hash differs: " + p)
    scope.git(repo, "diff", "--cached", "--check")
    if changed:
        scope.git(repo, "commit", "-m", "Refresh exact maintenance canonical products")
    result = scope.validate_descendant(repo, require_clean=True)
    classification = scope.check_classification(repo)
    print(json.dumps({"schema": "RHRC_MAINTENANCE_RELAY_V1", "parent": head,
                      "commit": result["checked_commit"], "tree": result["checked_tree"],
                      "changed_paths": changed, "product_hashes": len(active),
                      "classification": classification["classification"], "proof_acceptance": False}, sort_keys=True))


if __name__ == "__main__":
    main(*sys.argv[1:])

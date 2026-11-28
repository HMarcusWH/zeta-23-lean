#!/usr/bin/env python3
"""Review or materialize the exact #327 canonical refresh in a detached checkout."""

from __future__ import annotations

import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import stat
import subprocess
import sys
from zipfile import ZipFile

REPO_NAME = "HMarcusWH/zeta-23-lean"
REPO_ID = 1339954300
HEAD = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
TREE = "b6d5947c0ad92a363ee392cb2a66bd9ddec444e7"
BASE = "3aefdaa46a4a16c5fd9978b9cf65b251c38ca2c1"
BASE_TREE = "388cc6faa6a37bafa10538679bed54e978f1716b"
SOURCE_BRANCH = "repair/compact-window-20261128"
PATH_POLICY = "acbbf1ce5463a906eaaa827f2b4cda59df6b1b11fd9127f3fd9580571e636883"
RUN_ID = 46167574320
ATTEMPT = 1
JOB_ID = 141049665006
WORKFLOW_ID = 425927168
ARTIFACT_ID = 15277833743
ARTIFACT_NAME = "compact-canonical-46167574320-1"
ARCHIVE_SIZE = 13_707_535
ARCHIVE_SHA256 = "e42e85f359799524ba42d9e4ef5c79f6a7926b7f44f1de121cd25fcc50ab39a1"
PATCH_SIZE = 81_098_791
PATCH_SHA256 = "1a1e18e41d8ea747e8a8144a4b5078b2ce23010c4e7f5f76b58a7ce74dc48c4f"
POLICY = "research/RHRC/integration/documentation_combined/COMPACT_WINDOW_SCOPE.json"
SHA1 = re.compile(r"[0-9a-f]{40}")
SHA256 = re.compile(r"[0-9a-f]{64}")
ZIP_ENTRIES = {
    "input-head-tree.txt", "source-scope.json", "lean-version.txt", "python-version.txt",
    "exporter-build.log", "materialize.log", "canonical-check.log", "generated-state.patch",
    "generated-stat.txt", "generated-state.patch.sha256", "canonical-freshness.json",
}
PATHS = {
    "research/RHRC/ffbbp/generated/RHKG_CANDIDATE_REDUCTION_ASSURANCE.json",
    "research/RHRC/graph/generated/DOCUMENT_SEMANTIC_CLOSURE.json",
    "research/RHRC/graph/generated/ENTRYPOINT_REACHABILITY.json",
    "research/RHRC/graph/generated/MODULE_SEMANTIC_CLOSURE.json",
    "research/RHRC/graph/generated/REPOSITORY_COVERAGE.json",
    "research/RHRC/graph/generated/UNRESOLVED_GRAPH_ITEMS.json",
    "research/RHRC/graph/generated/lean_modules.jsonl",
    "research/RHRC/graph/generated/lean_source_declarations.jsonl",
    "research/RHRC/graph/generated/registry_nodes.jsonl",
    "research/RHRC/graph/generated/relations/relations-0.jsonl",
    "research/RHRC/graph/generated/relations/relations-1.jsonl",
    "research/RHRC/graph/generated/relations/relations-2.jsonl",
    "research/RHRC/graph/generated/relations/relations-3.jsonl",
    "research/RHRC/graph/generated/relations/relations-4.jsonl",
    "research/RHRC/graph/generated/relations/relations-5.jsonl",
    "research/RHRC/graph/generated/relations/relations-6.jsonl",
    "research/RHRC/graph/generated/relations/relations-7.jsonl",
    "research/RHRC/graph/generated/relations/relations-8.jsonl",
    "research/RHRC/graph/generated/relations/relations-9.jsonl",
    "research/RHRC/graph/generated/relations/relations-a.jsonl",
    "research/RHRC/graph/generated/relations/relations-b.jsonl",
    "research/RHRC/graph/generated/relations/relations-c.jsonl",
    "research/RHRC/graph/generated/relations/relations-d.jsonl",
    "research/RHRC/graph/generated/relations/relations-e.jsonl",
    "research/RHRC/graph/generated/relations/relations-f.jsonl",
    "research/RHRC/graph/generated/repository_files.jsonl",
    "research/RHRC/integration/generated/RH_CORE_SOURCE_ONLY_THEOREMS.jsonl",
    "research/RHRC/integration/generated/SOURCE_CANDIDATE_RESOLUTION.jsonl",
    "research/RHRC/integration/generated/SOURCE_CANDIDATE_SUMMARY.json",
    "research/RHRC/ool/generated/RHKG_OOL_PHASE_ATLAS.json",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def equal(value, expected, message):
    require(value == expected, message)


def unique_pairs(pairs):
    output = {}
    for key, value in pairs:
        require(key not in output, "Duplicate JSON key")
        output[key] = value
    return output


def read_json(data):
    value = json.loads(data, object_pairs_hook=unique_pairs)
    require(isinstance(value, dict), "Expected a JSON object")
    return value


def digest(data):
    return sha256(data).hexdigest()


def git(repo, *args, data=None):
    return subprocess.run(
        ["git", "--no-replace-objects", "-C", str(repo), "-c", "core.autocrlf=false",
         "-c", "core.hooksPath=/dev/null", *args],
        input=data, stdout=subprocess.PIPE, check=True,
    ).stdout


def git_id(repo, *args):
    value = git(repo, *args).decode("ascii").strip()
    require(SHA1.fullmatch(value), "Expected an exact Git object identity")
    return value


def tuple_of(obj, *names):
    return tuple(obj.get(name) for name in names)


def verify_metadata(artifact, run, job):
    equal(tuple_of(artifact, "id", "name", "size_in_bytes", "digest"),
          (ARTIFACT_ID, ARTIFACT_NAME, ARCHIVE_SIZE, "sha256:" + ARCHIVE_SHA256),
          "Unexpected Actions artifact identity")
    require(artifact.get("expired") is False, "Artifact has expired")
    equal(tuple_of(artifact["workflow_run"], "id", "head_sha", "head_branch",
                   "repository_id", "head_repository_id"),
          (RUN_ID, HEAD, SOURCE_BRANCH, REPO_ID, REPO_ID), "Unexpected artifact run or source")
    equal(tuple_of(run, "id", "run_attempt", "head_sha", "head_branch", "status", "conclusion", "workflow_id"),
          (RUN_ID, ATTEMPT, HEAD, SOURCE_BRANCH, "completed", "failure", WORKFLOW_ID),
          "Unexpected canonical producer run")
    for field in ("repository", "head_repository"):
        equal(tuple_of(run[field], "id", "full_name"), (REPO_ID, REPO_NAME), "Wrong producer repository")
    equal(tuple_of(job, "id", "run_id", "run_attempt", "head_sha", "status", "conclusion", "name"),
          (JOB_ID, RUN_ID, ATTEMPT, HEAD, "completed", "failure",
           "Compact repair canonical products and current-head freshness"), "Unexpected canonical job")
    steps = {step["number"]: step for step in job["steps"]}
    for num, name, outcome in (
        (6, "Bind the exact compact source and build unchanged canonical exporters", "success"),
        (7, "Regenerate and check all canonical products", "success"),
        (8, "Require current committed products to match the canonical producer", "failure"),
    ):
        equal(tuple_of(steps[num], "name", "status", "conclusion"), (name, "completed", outcome),
              "Unexpected canonical producer step outcome")
    equal(tuple_of(steps[9], "status", "conclusion"), ("completed", "success"), "Artifact upload failed")


def verify_archive(archive, clean_scope, active):
    equal((len(archive), digest(archive)), (ARCHIVE_SIZE, ARCHIVE_SHA256), "Archive bytes differ")
    with ZipFile(BytesIO(archive)) as zipped:
        entries = zipped.infolist()
        require(len(entries) == len(ZIP_ENTRIES) and set(zipped.namelist()) == ZIP_ENTRIES,
                "Missing, duplicate or unexpected ZIP entries")
        require(sum(item.file_size for item in entries) <= 125_000_000, "Oversized expanded ZIP")
        for item in entries:
            kind = stat.S_IFMT(item.external_attr >> 16)
            require(not item.is_dir() and kind in (0, stat.S_IFREG), "Nonregular ZIP entry")
        equal(zipped.read("input-head-tree.txt").decode("ascii").splitlines(),
              [HEAD, TREE], "Archived source identity differs")
        equal(read_json(zipped.read("source-scope.json")), clean_scope,
              "Archived source receipt differs from exact clean checkout")
        require(b"RHRC DERIVED STATE: PASS" in zipped.read("canonical-check.log"),
                "Missing regenerated-tree canonical check")
        freshness = read_json(zipped.read("canonical-freshness.json"))
        equal(tuple_of(freshness, "schema", "checked_commit", "checked_tree", "path_policy",
                       "candidate_regeneration", "candidate_check", "current_head_freshness",
                       "active_product_count", "frozen_product_count"),
              ("COMPACT_WINDOW_CANONICAL_FRESHNESS_V1", HEAD, TREE, PATH_POLICY,
               "PASS", "PASS", "STALE_REVIEWED_PATCH_REQUIRED", 77, 4), "Wrong freshness receipt")
        require(freshness.get("proof_acceptance") is False, "Unexpected proof acceptance assertion")
        equal(freshness["changed_generated_paths"], sorted(PATHS), "Reviewed 30-product path set differs")
        hashes = freshness["generated_sha256"]
        equal(set(hashes), active, "Freshness receipt fails to bind all 77 active products")
        require(all(isinstance(value, str) and SHA256.fullmatch(value) for value in hashes.values()),
                "Freshness receipt contains an invalid product hash")
        patch = zipped.read("generated-state.patch")
        equal(zipped.read("generated-state.patch.sha256").split(),
              [PATCH_SHA256.encode("ascii"), b"generated-state.patch"], "Wrong patch digest entry")
        equal((len(patch), digest(patch)), (PATCH_SIZE, PATCH_SHA256), "Patch bytes differ")
    return patch, hashes


def tree_rows(repo, commit_or_tree):
    rows = {}
    for record in git(repo, "ls-tree", "-r", "-z", commit_or_tree).rstrip(b"\0").split(b"\0"):
        metadata, name = record.split(b"\t", 1)
        mode, kind, blob = metadata.decode("ascii").split()
        path = name.decode("utf-8")
        require(path not in rows, "Duplicate Git path")
        rows[path] = (mode, kind, blob)
    return rows


def verify_delta(before, after, expected):
    equal(set(before), set(after), "Candidate added or removed a tracked path")
    changed = {path for path in before if before[path] != after[path]}
    equal(changed, expected, "Candidate changed an unreviewed path or omitted a product")
    for path in changed:
        old_mode, old_kind, old_blob = before[path]
        new_mode, new_kind, new_blob = after[path]
        equal((old_mode, old_kind, new_mode, new_kind),
              ("100644", "blob", "100644", "blob"), "Modified output is not a regular file")
        require(SHA1.fullmatch(old_blob) and SHA1.fullmatch(new_blob), "Invalid Git blob pair")


def stage_candidate(repo, patch, hashes, active):
    require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "Source checkout is dirty")
    git(repo, "apply", "--check", "--index", "-", data=patch)
    git(repo, "apply", "--index", "-", data=patch)
    git(repo, "diff", "--cached", "--check")
    require(not git(repo, "diff", "--name-only") and
            not git(repo, "ls-files", "--others", "--exclude-standard"),
            "Unexpected unstaged or untracked change")
    tree = git_id(repo, "write-tree")
    original = tree_rows(repo, HEAD)
    candidate = tree_rows(repo, tree)
    verify_delta(original, candidate, PATHS)
    products = []
    for path in sorted(active):
        equal(candidate[path][:2], ("100644", "blob"), "Generated output changed kind or mode")
        data = git(repo, "cat-file", "blob", candidate[path][2])
        output_digest = digest(data)
        equal(output_digest, hashes[path], "Regenerated product digest differs: " + path)
        if path in PATHS:
            products.append({"path": path, "old_git_blob": original[path][2], "new_git_blob": candidate[path][2],
                             "sha256": output_digest, "bytes": len(data)})
    return tree, products


def read_local_scope(repo):
    sys.path.insert(0, str(repo))
    from research.RHRC.integration.documentation_combined import compact_window_scope

    equal(digest((repo / POLICY).read_bytes()), PATH_POLICY, "Exact source policy differs")
    source = compact_window_scope.validate_descendant(repo, require_clean=True)
    equal(tuple_of(source, "schema", "status", "checked_commit", "checked_tree", "base", "base_tree", "path_policy"),
          ("RHRC_COMPACT_WINDOW_SOURCE_INSPECTION_V1", "PASS_SOURCE_SCOPE_ONLY", HEAD, TREE,
           BASE, BASE_TREE, PATH_POLICY), "Source policy output lacks the exact pinned tree")
    require(source.get("proof_acceptance") is False, "Source gate claimed proof acceptance")
    equal(tuple_of(source, "RH", "C1", "Step4"), ("OPEN", "OPEN", "OPEN"), "Project claim scope differs")
    _, active, _ = compact_window_scope.baseline(repo)
    require(len(active) == 77 and PATHS <= active, "Reviewed paths exceed the 77 active products")
    return source, active, compact_window_scope


def materialize(repo, tree, scope):
    commit = git_id(
        repo, "-c", "user.name=github-actions[bot]",
        "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit-tree", tree, "-p", HEAD, "-m", "chore: materialize reviewed compact-window canonical outputs",
    )
    equal(git(repo, "show", "-s", "--format=%P", commit).decode("ascii").split(),
          [HEAD], "Candidate has another parent")
    equal(git_id(repo, "rev-parse", commit + "^{tree}"), tree, "Candidate commit tree differs")
    git(repo, "checkout", "--detach", commit)
    candidate_scope = scope.validate_descendant(repo, require_clean=True)
    equal(tuple_of(candidate_scope, "checked_commit", "checked_tree", "path_policy", "status"),
          (commit, tree, PATH_POLICY, "PASS_SOURCE_SCOPE_ONLY"), "Candidate source scope differs")
    require(candidate_scope.get("proof_acceptance") is False, "Source gate claimed proof acceptance")
    equal(tuple_of(candidate_scope, "RH", "C1", "Step4"), ("OPEN", "OPEN", "OPEN"), "Candidate claim scope differs")
    classification = scope.check_classification(repo)
    equal(tuple_of(classification, "classification", "new_paths", "new_mathematics_modules", "terminal_claim"),
          ("PASS", 32, 8, "RH_OPEN"), "Candidate classification differs")
    return commit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--artifact-dir", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--review-receipt", type=Path,
                        help="create a detached commit only after reproducing the read-only review")
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    require(not args.receipt.resolve().is_relative_to(repo), "Keep relay results outside the source checkout")
    require(not args.artifact_dir.resolve().is_relative_to(repo), "Keep producer archive outside the source checkout")
    equal(git_id(repo, "rev-parse", "HEAD"), HEAD, "Checked source head differs")
    equal(git_id(repo, "rev-parse", "HEAD^{tree}"), TREE, "Checked source tree differs")
    equal(git(repo, "rev-parse", "--abbrev-ref", "HEAD").strip(), b"HEAD",
          "Use a detached disposable checkout")
    directory = args.artifact_dir
    verify_metadata(*(read_json((directory / name).read_bytes())
                      for name in ("artifact.json", "run.json", "job.json")))
    source, active, scope = read_local_scope(repo)
    patch, hashes = verify_archive((directory / "artifact.zip").read_bytes(), source, active)
    tree, products = stage_candidate(repo, patch, hashes, active)
    receipt = {
        "schema": "COMPACT_CANONICAL_RELAY_REVIEW_V1", "source_head": HEAD, "source_tree": TREE,
        "path_policy": PATH_POLICY, "producer_run": RUN_ID, "producer_attempt": ATTEMPT,
        "producer_job": JOB_ID, "artifact": ARTIFACT_ID, "archive_sha256": ARCHIVE_SHA256,
        "patch_sha256": PATCH_SHA256, "tree": tree, "products": products,
        "active_count": len(active), "frozen_count": 4, "proof_acceptance": False,
        "canonical_current_head": "FRESH_WORKFLOW_REQUIRED",
    }
    if args.review_receipt:
        equal(read_json(args.review_receipt.read_bytes()), receipt, "Read-only review receipt differs")
        receipt["staged_commit"] = materialize(repo, tree, scope)
        receipt["schema"] = "COMPACT_CANONICAL_RELAY_CANDIDATE_V1"
    args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Verified {len(products)} generated modifications at {tree}")


if __name__ == "__main__":
    main()

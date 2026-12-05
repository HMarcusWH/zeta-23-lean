"""Produce and independently check a generated-only child of a sealed December editorial head."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from research.RHRC.integration.documentation_combined import merge_all_scope as scope
from research.RHRC.integration.documentation_combined import december_editorial_scope
from research.RHRC.integration.opica_composition.canonical import load_bytes, require


PRODUCER = "RHRC_DECEMBER_EDITORIAL_CANONICAL_PRODUCER_V1"
CHECKER = "RHRC_DECEMBER_EDITORIAL_CANONICAL_INDEPENDENT_CHECK_V1"
MATERIALIZER = "research/RHRC/tools/materialize_derived_state.py"
PATCH = "generated-state.patch"


def git(repo, *args, **kwargs):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args], **kwargs,
    )


def text_git(repo, *args):
    return git(repo, *args).decode("ascii").strip()


def identity(repo, head):
    require(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "Invalid source commit")
    report = scope.validate_descendant(repo, require_clean=True)
    require(report.get("editorial_source_epoch") == december_editorial_scope.SCHEMA
            and report.get("editorial_base") == december_editorial_scope.BASE
            and report.get("editorial_archive") == december_editorial_scope.ARCHIVE
            and report.get("editorial_docs") == december_editorial_scope.DOCS
            and report.get("editorial_proof_acceptance") is False
            and report["checked_commit"] == head, "Not the requested sealed December editorial checkout")
    return {
        "parent": head,
        "source_tree": report["checked_tree"],
        "path_policy": report["path_policy"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "proof_acceptance": False,
    }


def inventory(repo):
    _, active, _ = scope.baseline(repo)
    require(len(active) == 77 and len(scope.REGISTERED_SHARDS) == 16
            and scope.REGISTERED_SHARDS <= active, "Canonical product inventory differs")
    return active


def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def hashes(repo, active):
    return {path: sha256((repo / path).read_bytes()).hexdigest() for path in sorted(active)}


def materialize(repo, flag):
    subprocess.run([sys.executable, "-B", MATERIALIZER, flag], cwd=repo, check=True)


def check_index(repo, before, names, active):
    tree = text_git(repo, "write-tree")
    require(scope.generated_delta(before, scope.tree(repo, tree), active) == names,
            "Index tree differs from the declared canonical product changes")
    require(not git(repo, "diff", "--name-only", "-z")
            and not git(repo, "ls-files", "--others", "--exclude-standard", "-z"),
            "Unexpected worktree changes remain after staging the canonical products")
    git(repo, "diff", "--cached", "--check")
    return tree


def produce(repo, head, output):
    binding = identity(repo, head)
    active = inventory(repo)
    before = scope.tree(repo, head)
    materialize(repo, "--write")
    materialize(repo, "--check")
    names = sorted(filter(None, git(repo, "diff", "--no-renames", "--name-only", "-z", "HEAD")
                          .decode("utf-8").split("\0")))
    require(set(names) <= active - scope.REGISTERED_SHARDS, "Producer modified protected paths")
    if names:
        git(repo, "add", "--", *names)
    tree = check_index(repo, before, names, active)
    patch = git(repo, "diff", "--cached", "--no-ext-diff", "--no-textconv", "--no-renames", "--binary", "HEAD")
    output.mkdir()
    (output / PATCH).write_bytes(patch)
    write(output / "canonical-producer.json", {
        **binding,
        "schema": PRODUCER,
        "candidate_tree": tree,
        "changed_generated_paths": names,
        "generated_sha256": hashes(repo, active),
        "patch_sha256": sha256(patch).hexdigest(),
        "materialize_write": "PASS",
        "materialize_check": "PASS",
    })


def prepare(repo, head, producer):
    binding = identity(repo, head)
    active = inventory(repo)
    info_path = producer / "canonical-producer.json"
    info = load_bytes(info_path.read_bytes())
    require(all(info.get(key) == value for key, value in binding.items())
            and info.get("schema") == PRODUCER
            and info.get("materialize_write") == info.get("materialize_check") == "PASS",
            "Canonical producer receipt does not match this checkout and run attempt")
    names, expected_hashes = info["changed_generated_paths"], info["generated_sha256"]
    require(isinstance(names, list) and all(isinstance(path, str) for path in names)
            and names == sorted(set(names)) and set(names) <= active - scope.REGISTERED_SHARDS
            and isinstance(expected_hashes, dict) and set(expected_hashes) == active,
            "Canonical producer changed paths or product inventory differ")
    patch = (producer / PATCH).resolve()
    require(sha256(patch.read_bytes()).hexdigest() == info["patch_sha256"]
            and bool(patch.stat().st_size) == bool(names), "Patch digest or presence differs")
    if names:
        git(repo, "apply", "--index", "--check", str(patch))
        git(repo, "apply", "--index", str(patch))
    tree = check_index(repo, scope.tree(repo, head), names, active)
    require(tree == info["candidate_tree"] and hashes(repo, active) == expected_hashes,
            "Candidate tree or canonical product hashes differ")
    commit = head
    if names:
        date = text_git(repo, "show", "-s", "--format=%ct", head) + " +0000"
        name, email = "github-actions[bot]", "41898282+github-actions[bot]@users.noreply.github.com"
        env = {
            **os.environ,
            "GIT_AUTHOR_NAME": name, "GIT_AUTHOR_EMAIL": email, "GIT_AUTHOR_DATE": date,
            "GIT_COMMITTER_NAME": name, "GIT_COMMITTER_EMAIL": email, "GIT_COMMITTER_DATE": date,
        }
        commit = git(repo, "-c", "commit.gpgSign=false", "commit-tree", tree, "-p", head,
                     "-m", "Refresh verified December editorial canonical products", env=env).decode("ascii").strip()
        git(repo, "checkout", "--detach", commit)
        require(text_git(repo, "show", "-s", "--format=%P", commit) == head, "Candidate parent differs")
    candidate = identity(repo, commit)
    require(candidate["source_tree"] == tree and candidate["path_policy"] == binding["path_policy"],
            "Candidate failed its sealed December editorial source recheck")
    return {
        **binding,
        "schema": CHECKER,
        "producer_receipt_sha256": sha256(info_path.read_bytes()).hexdigest(),
        "changed_generated_paths": names,
        "generated_sha256": expected_hashes,
        "candidate_commit": commit,
        "candidate_tree": tree,
        "materialize_check": "PASS",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("produce", "independent", "publish-check"))
    parser.add_argument("head")
    parser.add_argument("producer", type=Path)
    parser.add_argument("--checker", type=Path)
    args = parser.parse_args()
    repo = Path.cwd()
    if args.phase == "produce":
        produce(repo, args.head, args.producer)
        return
    require(args.checker is not None, "The independent checker receipt path is required")
    report = prepare(repo, args.head, args.producer)
    if args.phase == "independent":
        materialize(repo, "--check")
        require(identity(repo, report["candidate_commit"])["source_tree"] == report["candidate_tree"]
                and hashes(repo, set(report["generated_sha256"])) == report["generated_sha256"],
                "Independent check modified the candidate checkout")
        write(args.checker, report)
    else:
        require(load_bytes(args.checker.read_bytes()) == report,
                "Independent checker receipt differs from the reconstructed candidate")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()

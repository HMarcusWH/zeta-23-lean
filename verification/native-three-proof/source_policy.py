"""Enforce the reviewed native rate-transfer source delta against its exact parent."""

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys


PIN = "e8626e4f5545951d74d32d2efa1f8032b25b5b74"
TREE = "4b630291ca8bcdc911ca173860c18f4cb706dba7"
LOCK = "verification/native-three-proof/SOURCE_LOCK.json"
PARENT_POLICY = "verification/compact-window/SOURCE_POLICY.json"
GENERATED_MANIFEST = "research/RHRC/integration/opica_round4/BUILD_MANIFEST.json"
FROZEN_PRODUCTS = {
    "research/RHRC/graph/compiler/REGISTERED_DECLARATION_DEPENDENCIES.jsonl",
    "research/RHRC/ffbbp/generated/history/RHKG_CANDIDATE_REDUCTION_ASSURANCE_v1_PR265.json",
    "research/RHRC/ool/generated/history/RHKG_OOL_PHASE_ATLAS_v1_PR266.json",
    "research/RHRC/ool/generated/history/RHKG_OOL_ROUTE_CONTACTS_v1_PR266.jsonl",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def safe_path(name):
    path = PurePosixPath(name)
    require(re.fullmatch(r"[A-Za-z0-9._/-]+", name) and not path.is_absolute()
            and not {"..", "."}.intersection(path.parts) and path.as_posix() == name,
            f"unsafe source path: {name}")
    return path


def active_products(repo, base):
    rows = json.loads(git(repo, "show", f"{base}:{GENERATED_MANIFEST}"))["generated"]
    names = {row["path"] for row in rows}
    require(len(rows) == len(names) == 81 and FROZEN_PRODUCTS <= names,
            "inherited generated product inventory differs")
    return names - FROZEN_PRODUCTS


def tracked_file(repo, revision, name):
    row = git(repo, "ls-tree", revision, "--", name).decode().split("\t")[0].split()
    require(len(row) == 3 and row[:2] == ["100644", "blob"],
            f"source mode or blob differs: {name}")
    return row[2]


INTEGRATED_ANCHOR = "39a1a01ede45249d5cb6815b70a46689e66924d9"
NATIVE_STACK = "b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2"
NATIVE_STACK_TREE = "75991d9af7dbf45da720825237cb7e6aec1bc9ac"


def integrated_source(repo, head):
    """Authenticate the integrated checkout; historical source locks stay untouched."""
    repo = Path(repo)
    marker = repo / "research/RHRC/integration/documentation_combined/MERGE_ALL_SCOPE.json"
    env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1"}
    present = subprocess.run(["git", "-C", str(repo), "cat-file", "-e", INTEGRATED_ANCHOR+"^{commit}"],
                             env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if present.returncode:
        require(not marker.exists(), "Integrated anchor unavailable; refusing historical fallback")
        return None
    ancestry = subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor",
                               INTEGRATED_ANCHOR, head], env=env)
    require(ancestry.returncode in (0, 1), "Cannot authenticate integrated ancestry")
    if ancestry.returncode:
        require(not marker.exists(), "Unreviewed integrated source epoch")
        return None
    require(git(repo, "rev-parse", "HEAD").decode().strip() == head, "candidate head differs")
    require(git(repo, "rev-parse", NATIVE_STACK+"^{tree}").decode().strip() == NATIVE_STACK_TREE,
            "native projection tree differs")
    raw = subprocess.check_output([sys.executable, "-B", "-m",
        "research.RHRC.integration.documentation_combined.merge_all_scope", "--check"], cwd=repo, env=env)
    result = json.loads(raw)
    require(result["schema"] == "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1"
            and result["status"] == "PASS_SOURCE_SCOPE_ONLY" and result["checked_commit"] == head
            and result["checked_tree"] == git(repo, "rev-parse", head+"^{tree}").decode().strip(),
            "integrated source policy differs")
    return result


def validate(repo, head, base=PIN, tree=TREE, *, check_worktree=True):
    repo = Path(repo)
    require(re.fullmatch(r"[0-9a-f]{40}", head), "invalid candidate commit")
    if base == PIN and tree == TREE:
        integrated = integrated_source(repo, head)
        if integrated is not None:
            return {"base": PIN, "base_tree": TREE, "projection_head": NATIVE_STACK,
                    "generated": integrated["delta"]["generated"],
                    "authored_paths": sorted(set(integrated["delta"]["added"]+integrated["delta"]["edited"]))}
    require(git(repo, "rev-parse", "HEAD").decode().strip() == head, "candidate head differs")
    require(git(repo, "rev-parse", f"{base}^{{tree}}").decode().strip() == tree,
            "compact source tree differs")
    subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", base, head], check=True)
    if check_worktree:
        require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "dirty candidate checkout")
    raw_lock = git(repo, "show", f"{head}:{LOCK}")
    tracked_file(repo, head, LOCK)
    if check_worktree:
        lock = repo / LOCK
        require(not lock.is_symlink() and lock.read_bytes() == raw_lock, "source lock differs")
    policy = json.loads(raw_lock)
    require(set(policy) == {"schema", "base", "base_tree", "compact_policy_sha256", "delta"}
            and policy["schema"] == "NATIVE_THREE_PROOF_SOURCE_LOCK_V1"
            and policy["base"] == base and policy["base_tree"] == tree,
            "reviewed source-lock identity differs")
    parent_policy = git(repo, "show", f"{base}:{PARENT_POLICY}")
    require(sha(parent_policy) == policy["compact_policy_sha256"], "compact policy digest differs")
    delta = policy["delta"]
    by_name = {row["path"]: row for row in delta}
    require(len(by_name) == len(delta) and LOCK not in by_name, "duplicate or recursive delta")
    generated = active_products(repo, base)
    require(by_name.keys().isdisjoint(generated | FROZEN_PRODUCTS),
            "generated product entered authored source lock")
    raw = git(repo, "diff", "--name-status", "--no-renames", base, head).decode()
    expected = {f"{row['status']}\t{row['path']}" for row in delta} | {"A\t" + LOCK}
    actual = set(raw.splitlines())
    generated_changes = actual - expected
    require(expected <= actual and generated_changes <= {"M\t" + name for name in generated},
            "unreviewed or missing candidate paths")
    changed_products = sorted(change[2:] for change in generated_changes)
    for name in changed_products:
        tracked_file(repo, base, name)
        tracked_file(repo, head, name)
    for row in delta:
        require(set(row) == {"path", "status", "sha256", "preimage", "git_blob"}
                and row["status"] in {"A", "M"}, "invalid source-lock row")
        name = row["path"]
        file = repo / safe_path(name)
        require(tracked_file(repo, head, name) == row["git_blob"], f"source blob differs: {name}")
        data = git(repo, "show", f"{head}:{name}")
        require(sha(data) == row["sha256"], f"source hash differs: {name}")
        if check_worktree:
            require(not file.is_symlink() and all(not p.is_symlink() for p in file.parents if p != repo),
                    f"symlink in reviewed source path: {name}")
            require(file.read_bytes() == data, f"working source differs: {name}")
        if row["status"] == "M":
            before = git(repo, "show", f"{base}:{name}")
            require(sha(before) == row["preimage"], f"overlay preimage differs: {name}")
        else:
            require(row["preimage"] is None, f"addition has a preimage: {name}")
    return {"base": base, "base_tree": tree, "generated": changed_products,
            "authored_paths": sorted(by_name.keys() | {LOCK})}


if __name__ == "__main__":
    result = validate(Path.cwd(), sys.argv[1])
    print("Reviewed native source delta confirmed", sys.argv[1],
          len(result["authored_paths"]), len(result["generated"]))

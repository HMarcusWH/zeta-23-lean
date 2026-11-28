"""Enforce the reviewed native rate-transfer source delta against its exact parent."""

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys


PIN = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
TREE = "b6d5947c0ad92a363ee392cb2a66bd9ddec444e7"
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


def validate(repo, head, base=PIN, tree=TREE, *, check_worktree=True):
    require(re.fullmatch(r"[0-9a-f]{40}", head), "invalid candidate commit")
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

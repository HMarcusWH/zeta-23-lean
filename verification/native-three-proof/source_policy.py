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


def validate(repo, head, base=PIN, tree=TREE):
    require(re.fullmatch(r"[0-9a-f]{40}", head), "invalid candidate commit")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == head, "candidate head differs")
    require(git(repo, "rev-parse", f"{base}^{{tree}}").decode().strip() == tree,
            "compact source tree differs")
    subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", base, head], check=True)
    require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "dirty candidate checkout")
    lock = repo / LOCK
    raw_lock = git(repo, "show", f"{head}:{LOCK}")
    require(not lock.is_symlink() and lock.read_bytes() == raw_lock, "source lock differs")
    lock_mode = git(repo, "ls-tree", head, "--", LOCK).split(None, 1)[0]
    require(lock_mode == b"100644", "source lock is not an ordinary tracked file")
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
    raw = git(repo, "diff", "--name-status", "--no-renames", base, head).decode()
    expected = {f"{row['status']}\t{row['path']}" for row in delta} | {"A\t" + LOCK}
    require(set(raw.splitlines()) == expected, "unreviewed or missing candidate paths")
    for row in delta:
        require(set(row) == {"path", "status", "sha256", "preimage", "git_blob"}
                and row["status"] in {"A", "M"}, "invalid source-lock row")
        name = row["path"]
        file = repo / safe_path(name)
        require(not file.is_symlink() and all(not p.is_symlink() for p in file.parents if p != repo),
                f"symlink in reviewed source path: {name}")
        mode, kind, git_blob = git(repo, "ls-tree", head, "--", name).decode().split("\t")[0].split()
        require(mode == "100644" and kind == "blob" and git_blob == row["git_blob"],
                f"source mode or blob differs: {name}")
        data = git(repo, "show", f"{head}:{name}")
        require(file.read_bytes() == data and sha(data) == row["sha256"], f"source hash differs: {name}")
        if row["status"] == "M":
            before = git(repo, "show", f"{base}:{name}")
            require(sha(before) == row["preimage"], f"overlay preimage differs: {name}")
        else:
            require(row["preimage"] is None, f"addition has a preimage: {name}")
    print(f"Reviewed native source delta confirmed for {head} with {len(delta)} authored paths")


if __name__ == "__main__":
    validate(Path.cwd(), sys.argv[1])

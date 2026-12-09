#!/usr/bin/env python3
"""Sparse orchestration of the unchanged pinned compact source staging chain.

This prepares authenticated sources only; it does not run Lean or promote claims.
Historical validator, policy, fixture and source-lock bytes remain unchanged.
Missing objects cause a stop with an exact recovery manifest before checkout.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

R23 = "994a89572452c01085e1528adc279c7cc4c514e1"
PARENT = "4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af"
COMPACT = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
STRICT = "75c200a9c90f96c5b67e468afd1d8a3afeda4188"
R7 = "7b2414b97cbfefabf15e23707d31b02708c59284"
FREEZE = "ac1f14e833d7067f0b1ebb78a238163023cd94d4"
DEFAULT_HEAD = "35de178dbbca5700ec884f368ec7849075a296fe"
PINS = {"r7": R7, "strict": STRICT, "compact": COMPACT, "parent": PARENT, "r23": R23}
ENV = {
    **os.environ,
    "PYTHONDONTWRITEBYTECODE": "1",
    "GIT_NO_REPLACE_OBJECTS": "1",
    "GIT_NO_LAZY_FETCH": "1",
    "GIT_OPTIONAL_LOCKS": "0",
}
TEXT_SUFFIXES = {".lean", ".py", ".sh", ".json", ".toml", ".md", ".txt", ".yml", ".yaml", ".csv"}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def git(repo, *args, data=None):
    return subprocess.check_output(
        ["git", "-C", str(repo), *args], input=data, env=ENV
    )

def text(repo, *args):
    return git(repo, *args).decode().strip()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def tree_entries(repo, ref):
    rows = []
    for raw in git(repo, "ls-tree", "-r", "-z", ref).split(b"\0"):
        if not raw:
            continue
        header, name = raw.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        rows.append({"path": name.decode(), "mode": mode, "kind": kind, "sha": oid, "ref": ref})
    return rows

def select(name, path):
    # These integrated source policies hash every tracked file and reject sparse
    # index flags. Their complete working trees must be materialized unchanged.
    if name in {"parent", "r23"}:
        return True
    p = Path(path)
    if path in {
        "Zeta23.lean", "Zeta23Arithmetic.lean", "lakefile.toml", "lakefile.lean",
        "lake-manifest.json", "lean-toolchain",
    }:
        return True
    if path.startswith(("Zeta23/", "Zeta23Arithmetic/")):
        return p.suffix == ".lean" or p.name in {
            "LICENSE", "NOTICE", "ATTRIBUTION.md", "REFERENCES.md", "GUIDE.md", "PORT_NOTICE.md"
        }
    if path.startswith("verification/"):
        return p.suffix in TEXT_SUFFIXES
    if path.startswith(".github/workflows/"):
        return p.suffix in {".yml", ".yaml"}
    if name in {"parent", "r23"}:
        if path.startswith("research/") and p.suffix == ".py":
            return True
        if path.startswith("research/RHRC/integration/") and p.suffix == ".json":
            return True
        if path in {
            "research/RHRC/graph/FILE_CLASSES.json",
            "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json",
        }:
            return True
    return False

def missing_objects(repo, plans):
    by_oid = {}
    for rows in plans.values():
        for row in rows:
            require(row["kind"] == "blob", "non-blob selected")
            require(row["mode"] in {"100644", "100755"}, "unexpected selected file mode")
            by_oid.setdefault(row["sha"], []).append(row)
    oids = sorted(by_oid)
    result = git(
        repo, "cat-file", "--batch-check=%(objectname) %(objecttype)",
        data=("".join(oid + "\n" for oid in oids)).encode(),
    ).decode().splitlines()
    require(len(result) == len(oids), "incomplete Git object check")
    missing = []
    for oid, line in zip(oids, result, strict=True):
        if line == oid + " missing":
            missing.extend(by_oid[oid])
        else:
            require(line == oid + " blob", "unexpected object-check result: " + line)
    return missing

def install_recovered_blobs(repo, missing, recovered):
    """Recover separately supplied exact blobs, each named by its expected SHA."""
    if recovered is None:
        return
    for oid in sorted({row["sha"] for row in missing}):
        path = recovered / oid
        if not path.is_file():
            continue
        raw = path.read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(actual == oid, "recovered blob identity differs: " + oid)
        written = git(repo, "hash-object", "-w", "--stdin", data=raw).decode().strip()
        require(written == oid, "Git stored a different recovered blob")

def verify_sparse_worktree(repo, destination, ref, rows):
    require(destination.is_dir() and not destination.is_symlink(),
            "worktree is missing or a symlink: " + str(destination))
    require(
        text(destination, "rev-parse", "--path-format=absolute", "--git-common-dir")
        == text(repo, "rev-parse", "--path-format=absolute", "--git-common-dir"),
        "worktree belongs to another repository: " + str(destination),
    )
    require(text(destination, "rev-parse", "HEAD") == ref, "wrong worktree head")
    require(
        not text(destination, "status", "--porcelain", "--untracked-files=all"),
        "historical worktree is dirty",
    )
    index = {}
    for raw in git(destination, "ls-files", "--stage", "-z").split(b"\0"):
        if not raw:
            continue
        header, name = raw.split(b"\t", 1)
        mode, oid, stage = header.decode().split()
        require(stage == "0", "unmerged historical index entry")
        index[name.decode()] = (mode, oid)
    for row in rows:
        name, oid, mode = row["path"], row["sha"], row["mode"]
        require(index.get(name) == (mode, oid), "selected index identity differs: " + name)
        path = destination / name
        require(path.is_file() and not path.is_symlink(),
                "selected file is missing or a symlink: " + name)
        require(not any(p.is_symlink() for p in path.parents if p != destination
                        and destination in p.parents), "symlink in selected path: " + name)
        raw = path.read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(actual == oid, "selected worktree bytes differ: " + name)
        require(bool(path.stat().st_mode & 0o111) == (mode == "100755"),
                "selected executable mode differs: " + name)
    return destination

def sparse_worktree(repo, root, name, ref, rows):
    destination = root / name
    require(not destination.exists(), "worktree already exists: " + str(destination))
    git(repo, "worktree", "add", "--detach", "--no-checkout", str(destination), ref)
    git(destination, "sparse-checkout", "init", "--no-cone")
    patterns = []
    for row in rows:
        path = row["path"]
        require(
            not any(c in path for c in "*?[]\\") and "\n" not in path,
            "unsafe sparse pattern: " + path,
        )
        patterns.append("/" + path)
    git(
        destination, "sparse-checkout", "set", "--no-cone", "--stdin",
        data=("\n".join(patterns) + "\n").encode(),
    )
    # --no-checkout leaves a new worktree index empty. Initialize it only after
    # installing the sparse patterns so Git materializes the selected files.
    git(destination, "read-tree", "-mu", "HEAD")
    return verify_sparse_worktree(repo, destination, ref, rows)

def run_logged(label, command, cwd, out, env):
    logfile = out / (label + ".log")
    print("START", label, flush=True)
    with logfile.open("wb") as stream:
        completed = subprocess.run(
            command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT
        )
    if completed.returncode:
        print(logfile.read_text(errors="replace")[-12000:], file=sys.stderr)
        raise RuntimeError(f"{label} exited {completed.returncode}; see {logfile}")
    print("PASS", label, flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--worktrees", type=Path, required=True)
    parser.add_argument("--stage", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--head", default=DEFAULT_HEAD)
    parser.add_argument("--recovered-blobs", type=Path)
    parser.add_argument("--reuse-worktrees", action="store_true",
                        help="reuse only exact pinned, clean worktrees with matching selected bytes")
    parser.add_argument("--preflight-only", action="store_true")
    args = parser.parse_args()
    repo, worktrees, stage, out = (
        args.repo.resolve(), args.worktrees.resolve(),
        args.stage.resolve(), args.out.resolve()
    )
    require(text(repo, "rev-parse", "HEAD") == args.head, "candidate head differs")
    require(stage != out and stage not in out.parents, "receipts inside stage")
    require(stage != repo and repo not in stage.parents, "stage inside repository")
    require(not stage.exists(), "stage destination already exists")
    if args.reuse_worktrees:
        require(worktrees.is_dir() and not worktrees.is_symlink(),
                "reuse worktree directory is missing or a symlink")
        require({p.name for p in worktrees.iterdir()} == set(PINS),
                "reuse worktree directory does not contain exactly the historical pins")
    else:
        require(not worktrees.exists(), "choose a fresh worktree directory or --reuse-worktrees")
    out.mkdir(parents=True, exist_ok=True)

    plans = {
        name: [row for row in tree_entries(repo, ref) if select(name, row["path"])]
        for name, ref in PINS.items()
    }
    missing = missing_objects(repo, plans)
    install_recovered_blobs(repo, missing, args.recovered_blobs)
    missing = missing_objects(repo, plans)
    write_json(out / "sparse-source-plan.json", {
        "candidate_head": args.head,
        "candidate_tree": text(repo, "rev-parse", "HEAD^{tree}"),
        "historical_pins": PINS,
        "selected_files": plans,
        "missing_blobs": missing,
        "proof_acceptance": False,
    })
    if missing:
        write_json(out / "missing-blobs.json", missing)
        raise RuntimeError(
            f"{len(missing)} selected historical file occurrences have missing "
            f"Git blobs; recover exact objects listed in {out / 'missing-blobs.json'}"
        )
    wt = None
    if args.reuse_worktrees:
        wt = {
            name: verify_sparse_worktree(repo, worktrees / name, ref, plans[name])
            for name, ref in PINS.items()
        }
        write_json(out / "reused-worktree-verification.json", {
            "historical_pins": PINS,
            "selected_files_verified": {name: len(plans[name]) for name in PINS},
            "verification": "same repository; exact HEAD; clean index/worktree; selected index, bytes and modes",
            "proof_acceptance": False,
        })
    if args.preflight_only:
        print("SPARSE_OBJECT_PREFLIGHT_PASS")
        return

    if wt is None:
        worktrees.mkdir(parents=True)
        wt = {
            name: sparse_worktree(repo, worktrees, name, ref, plans[name])
            for name, ref in PINS.items()
        }
    r23out = out / "r23"
    compactout = r23out / "compact"
    strictout = compactout / "strict"
    strictout.mkdir(parents=True, exist_ok=True)
    env = {
        **ENV,
        "STEP4_REPLAY_SCOPE": "continuation-intake-core",
        "STEP4_REPLAY_PURPOSE": "stock",
        "STEP4_SUCCESSOR_EXPECTED_FREEZE": FREEZE,
    }
    py = [sys.executable, "-B"]

    run_logged("01-strict", [
        *py, str(wt["strict"] / "verification/opica-strict-step4/stage.py"),
        "--repo", str(wt["strict"]), "--baseline", str(wt["r7"]),
        "--stage", str(stage),
        "--baseline-receipt", str(strictout / "r7-source.json"),
        "--receipt", str(strictout / "source.json"), "--head", STRICT,
    ], wt["strict"], out, env)

    run_logged("02-compact", [
        *py, str(wt["compact"] / "verification/compact-window/stage.py"),
        "--repo", str(wt["compact"]), "--historical", str(wt["strict"]),
        "--stage", str(stage), "--out", str(compactout), "--head", COMPACT,
    ], wt["compact"], out, env)

    run_logged("03-parent-policy", [
        *py, "verification/native-three-proof/source_policy.py", PARENT,
    ], wt["parent"], out, env)

    run_logged("04-frontier", [
        *py, "verification/native-three-proof/frontier.py",
        "prepare", str(stage), str(r23out), PARENT,
    ], wt["parent"], out, env)

    for mode in ("apply", "verify"):
        run_logged("05-overlay-" + mode, [
            *py, "-m",
            "research.RHRC.integration.opica_round7_unified_compression.stage_overlay",
            mode, str(stage), str(r23out),
        ], wt["parent"], out, env)

    run_logged("06-r23", [
        *py, "verification/step4-pr333/replay_successor.py",
        "compact", str(stage), str(r23out), "prepare",
    ], wt["r23"], out, env)

    run_logged("07-current", [
        *py, str(repo / "verification/step4-pr333/s3_direct.py"),
        "prepare", str(stage), str(out),
    ], repo, out, env)

    require(
        (stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
        "staged toolchain differs",
    )
    manifest = json.loads((stage / "lake-manifest.json").read_text())
    require(
        [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"]
        == ["56a005855ea17e0b0958f73ec801ae140b0a1679"],
        "staged Mathlib differs",
    )
    require(not any((stage / ".lake/build").rglob("*.olean")), "inherited project objects")
    print("PINNED_SOURCE_STAGE_PREPARED")
    print("No Lean proof or scientific admission established.")

if __name__ == "__main__":
    main()

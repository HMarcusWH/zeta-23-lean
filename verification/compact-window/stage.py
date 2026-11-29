#!/usr/bin/env python3
"""Authenticate an additive compact composition over the checked strict stage.

Historical source guards run on their own pinned checkout. This module never
rewrites a historical guard or imports the original arithmetic supplier.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

HERE = Path(__file__).resolve().parent
PREFIX = "verification/compact-window/"
STRICT = "75c200a9c90f96c5b67e468afd1d8a3afeda4188"
STRICT_TREE = "407055394277264c2a804ba42c2413fc375cea87"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
CONDITIONAL_SOURCE = "c77d4f30451052bb2b6720275649be43e0762f71"
MATH_FILES = tuple("Zeta23/RHReference/" + name + ".lean" for name in (
    "DirectWindowContract", "DirectWindowEnergy", "CofinalEnergyClosure",
    "DirectDisplacementClosure", "CompactWindowTransfer", "CompactWindowSource",
    "CompactWindowAdapter", "CompactDisplacementAdapter",
))
ASSETS = {
    "AuditCore.lean": "CompactWindowAudit/Core.lean",
    "Audit.lean": "CompactWindowAudit/Roots.lean",
    "Expected.lean": "CompactWindowAudit/Expected.lean",
    "SmokeFixtures.lean": "CompactWindowAudit/SmokeFixtures.lean",
    "AuditSmoke.lean": "CompactWindowAudit/Smoke.lean",
    **{"comparator/" + name: "compact_comparator/" + name for name in (
        "CompactWindowsChallenge.lean", "CompactWindowsSolution.lean",
        "CompactDisplacementChallenge.lean", "CompactDisplacementSolution.lean",
        "windows.json", "displacement.json",
    )},
}
LAKE_CONFIG = '''
[[lean_lib]]
name = "CompactWindowAudit"
roots = ["CompactWindowAudit.Core", "CompactWindowAudit.SmokeFixtures"]
globs = ["CompactWindowAudit.+"]

[[lean_lib]]
name = "CompactWindowsChallenge"
srcDir = "compact_comparator"

[[lean_lib]]
name = "CompactWindowsSolution"
srcDir = "compact_comparator"

[[lean_lib]]
name = "CompactDisplacementChallenge"
srcDir = "compact_comparator"

[[lean_lib]]
name = "CompactDisplacementSolution"
srcDir = "compact_comparator"
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def git_text(repo, *args):
    return git(repo, *args).decode().strip()


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def safe(path):
    p = PurePosixPath(path)
    require(isinstance(path, str) and re.fullmatch(r"[A-Za-z0-9._/-]+", path)
            and not p.is_absolute() and p.as_posix() == path
            and not {".", ".."}.intersection(p.parts), "unsafe source path")
    return p


def inventory(stage):
    rows = []
    for parent, dirs, files in os.walk(stage):
        dirs[:] = sorted(d for d in dirs if d != ".lake")
        for name in dirs + files:
            require(not (Path(parent) / name).is_symlink(), "symlink in effective source")
        for name in files:
            path = Path(parent) / name
            require(path.suffix not in {".olean", ".ilean", ".so", ".a", ".dll"},
                    "compiler object in source inventory")
            rows.append({"path": path.relative_to(stage).as_posix(),
                         "sha256": digest(path.read_bytes())})
    return sorted(rows, key=lambda r: r["path"])


def validate_policy(policy):
    require(set(policy) == {"schema", "strict_commit", "strict_tree", "toolchain",
                            "mathlib", "conditional_source", "modules"}
            and policy["schema"] == "COMPACT_WINDOW_SOURCE_POLICY_V1"
            and policy["strict_commit"] == STRICT and policy["strict_tree"] == STRICT_TREE
            and policy["toolchain"] == TOOLCHAIN and policy["mathlib"] == MATHLIB
            and policy["conditional_source"] == CONDITIONAL_SOURCE,
            "compact policy identity mismatch")
    rows = policy["modules"]
    require(len(rows) == len(MATH_FILES)
            and {r["path"] for r in rows} == set(MATH_FILES),
            "compact source inventory mismatch")
    for row in rows:
        require(set(row) == {"path", "git_blob", "sha256"}
                and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
                and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]),
                "invalid compact source identity")
        safe(row["path"])


def verify_row(row, raw):
    require(blob(raw) == row["git_blob"] and digest(raw) == row["sha256"],
            "compact source bytes differ: " + row["path"])


def seal(repo):
    """Explicitly refresh hashes for the fixed eight-file inventory only."""
    rows = []
    for path in MATH_FILES:
        raw = (repo / path).read_bytes()
        rows.append({"path": path, "git_blob": blob(raw), "sha256": digest(raw)})
    policy = {"schema": "COMPACT_WINDOW_SOURCE_POLICY_V1", "strict_commit": STRICT,
              "strict_tree": STRICT_TREE, "toolchain": TOOLCHAIN, "mathlib": MATHLIB,
              "conditional_source": CONDITIONAL_SOURCE, "modules": rows}
    validate_policy(policy)
    write(HERE / "SOURCE_POLICY.json", policy)


def stage_sources(repo, historical, stage, out, head):
    require(git_text(repo, "rev-parse", "HEAD") == head, "current checkout head differs")
    require(not git_text(repo, "status", "--porcelain", "--untracked-files=no"),
            "tracked current source is dirty")
    require(git_text(historical, "rev-parse", "HEAD") == STRICT
            and git_text(historical, "rev-parse", "HEAD^{tree}") == STRICT_TREE,
            "historical strict checkout differs")
    historical_receipt = out / "strict/source.json"
    previous = read(historical_receipt)
    require(previous["schema"] == "STRICT_STEP4_STAGE_V1"
            and previous["head"] == STRICT and previous["tree"] == STRICT_TREE
            and previous["toolchain"] == TOOLCHAIN and previous["mathlib"] == MATHLIB
            and previous["files"] == inventory(stage), "historical strict source differs")
    policy_path = HERE / "SOURCE_POLICY.json"
    raw_policy = git(repo, "show", head + ":" + PREFIX + "SOURCE_POLICY.json")
    require(raw_policy == policy_path.read_bytes(), "uncommitted compact policy")
    policy = json.loads(raw_policy)
    validate_policy(policy)
    for row in policy["modules"]:
        path = row["path"]
        raw = git(repo, "show", head + ":" + path)
        require((repo / path).read_bytes() == raw, "working source differs: " + path)
        verify_row(row, raw)
        if path in MATH_FILES[:4]:
            require(raw == git(repo, "show", CONDITIONAL_SOURCE + ":" + path),
                    "copied conditional theorem differs from its pinned source")
        target = stage / safe(path)
        require(not target.exists(), "additive source would overwrite historical file")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    controls = {}
    for source, destination in ASSETS.items():
        path = PREFIX + source
        raw = git(repo, "show", head + ":" + path)
        require(raw == (repo / path).read_bytes(), "uncommitted compact control")
        target = stage / safe(destination)
        require(not target.exists(), "control would overwrite historical source")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        controls[path] = digest(raw)
    for name in ("stage.py", "run.sh", "evidence.py", "test_controls.py", "ROOTS.json"):
        path = PREFIX + name
        raw = git(repo, "show", head + ":" + path)
        require(raw == (repo / path).read_bytes(), "uncommitted compact verifier")
        controls[path] = digest(raw)
    config = stage / "lakefile.toml"
    config.write_bytes(config.read_bytes() + LAKE_CONFIG.encode())
    data = {"schema": "COMPACT_WINDOW_STAGE_V1", "head": head,
            "tree": git_text(repo, "rev-parse", head + "^{tree}"),
            "strict_commit": STRICT, "strict_tree": STRICT_TREE,
            "strict_source_sha256": digest(historical_receipt.read_bytes()),
            "r7_source_sha256": digest((out / "strict/r7-source.json").read_bytes()),
            "toolchain": TOOLCHAIN, "mathlib": MATHLIB,
            "policy_sha256": digest(raw_policy), "controls": controls,
            "files": inventory(stage)}
    require(not (out / "source.json").exists(), "source receipt already exists")
    write(out / "source.json", data)
    verify_stage(stage, out / "source.json")


def verify_stage(stage, receipt):
    data = read(receipt)
    require(data["schema"] == "COMPACT_WINDOW_STAGE_V1"
            and data["strict_commit"] == STRICT and data["strict_tree"] == STRICT_TREE
            and data["toolchain"] == TOOLCHAIN and data["mathlib"] == MATHLIB
            and data["files"] == inventory(stage), "compact effective source drift")
    require((stage / "lean-toolchain").read_text().strip() == TOOLCHAIN, "toolchain pin drift")
    packages = read(stage / "lake-manifest.json")["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB],
            "Mathlib pin drift")
    print("COMPACT_WINDOW_EFFECTIVE_SOURCE_PASS", data["head"], data["tree"], len(data["files"]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--historical", type=Path)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--head")
    parser.add_argument("--seal", action="store_true")
    parser.add_argument("--verify-stage", action="store_true")
    args = parser.parse_args()
    if args.seal:
        seal(args.repo)
    elif args.verify_stage:
        verify_stage(args.stage, args.out / "source.json")
    else:
        stage_sources(args.repo, args.historical, args.stage, args.out, args.head)


if __name__ == "__main__":
    main()

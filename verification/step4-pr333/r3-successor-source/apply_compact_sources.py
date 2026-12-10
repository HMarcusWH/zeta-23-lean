#!/usr/bin/env python3
"""Carry reviewed support repairs into the separate compact source epoch."""

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from replay_successor import tracked_inventory

MANIFEST_SHA256 = "5ff6099dbbaa7acd5002b49fe0dee962c9c607aa4e62afdac80485dff6641b34"
PATHS = {
    "Zeta23Arithmetic/Lib/DiscreteSeries/CuspKernel/CircleMean.lean",
    "Zeta23Arithmetic/Lib/General/Analysis/HolomorphicIntegral.lean",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])


def digest(raw):
    return sha256(raw).hexdigest()


def blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\x00" + raw).hexdigest()


def apply(repo, stage, receipt_path, manifest_path):
    require(stage != repo and repo not in stage.parents and not any((stage / ".lake/build").rglob("*.olean*")),
            "compact support repairs need a fresh stage outside the source checkout")
    require((stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0", "wrong compact epoch")
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    tree = git(repo, "rev-parse", "HEAD^{tree}").decode().strip()
    manifest_raw = manifest_path.read_bytes()
    relative = manifest_path.relative_to(repo).as_posix()
    require(digest(manifest_raw) == MANIFEST_SHA256 and git(repo, "show", head + ":" + relative) == manifest_raw,
            "reviewed compact support-repair manifest differs")
    historical = receipt_path.read_bytes()
    effective = json.loads(historical)
    require(effective.get("head") == head and effective.get("tree") == tree
            and effective["sources"] == tracked_inventory(stage) and "reviewed_r3_compact_repairs" not in effective,
            "compact stage differs from the original authenticated preparation")
    records = [row for row in json.loads(manifest_raw)["compact_changes"] if row["path"] in PATHS]
    require(len(records) == len(PATHS) and {row["path"] for row in records} == PATHS,
            "compact support-repair population differs")
    staged = {}
    bindings = []
    for row in records:
        name = row["path"]
        path = stage / name
        require(not path.is_symlink() and path.resolve().is_relative_to(stage), "invalid stage repair file: " + name)
        before, after = path.read_bytes(), git(repo, "show", head + ":" + name)
        require(blob(before) == row["preimage_git_blob"] and blob(after) == row["postimage_git_blob"]
                and digest(before) == row.get("preimage_sha256", digest(before))
                and digest(after) == row.get("postimage_sha256", digest(after))
                and row["literal_headers_unchanged"] is True, "compact stage repair identity differs: " + name)
        staged[path] = after
        effective["sources"][name] = digest(after)
        bindings.append({"path": name, "before_blob": blob(before), "after_blob": blob(after),
                         "before_sha256": digest(before), "after_sha256": digest(after)})
    predecessor = receipt_path.with_name("s3-source-before-r3-support-repairs.json")
    with predecessor.open("xb") as output:
        output.write(historical)
    for path, after in staged.items():
        path.write_bytes(after)
    require(effective["sources"] == tracked_inventory(stage), "unexpected compact stage source change")
    effective["reviewed_r3_compact_repairs"] = {"schema": "PR333_R3_COMPACT_SUPPORT_REPAIRS_V1",
        "manifest_sha256": MANIFEST_SHA256, "predecessor_receipt": predecessor.name,
        "predecessor_receipt_sha256": digest(historical), "paths": bindings, "proof_acceptance": False}
    receipt_path.write_text(json.dumps(effective, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    apply(REPO, args.stage.resolve(), args.receipt.resolve(), HERE / "REPAIRS.json")


if __name__ == "__main__":
    main()

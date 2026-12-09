#!/usr/bin/env python3
"""Apply the one reviewed CountByIntegralChi repair to a fresh compact stage.

Historical repository source, source locks and original stage receipt stay
unchanged. The effective receipt explicitly identifies this additional overlay.
No compiler success is inferred from patch application.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[2]
REPO = VERIFY.parents[1]
sys.path.insert(0, str(VERIFY))
from m36_policy import require
from replay_successor import tracked_inventory

PATH = "Zeta23/ThmE/CountByIntegralChi.lean"
BEFORE = "924cc5c863b9429d18c53faf2ddb99bf66010592"
AFTER = "89f83e0de1709632b549775a3f67406629475327"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def transform(data, manifest):
    require(manifest["schema"] == "STEP4_ANALYTIC_STAGE_COMPATIBILITY_V1"
            and manifest["compiler"] == "leanprover/lean4:v4.35.0"
            and manifest["mathlib_commit"] == MATHLIB
            and manifest["original_sources_changed"] is False
            and manifest["original_source_lock_changed"] is False
            and manifest["proof_acceptance"] is False, "compatibility scope/epoch changed")
    require(len(manifest["rows"]) == 1, "unexpected compatibility population")
    row = manifest["rows"][0]
    require(row["path"] == PATH and row["before_git_blob"] == BEFORE
            and row["after_git_blob"] == AFTER, "unreviewed compatibility identity")
    require(blob(data) == BEFORE and digest(data) == row["before_sha256"], "staged preimage mismatch")
    text = data.decode()
    require(len(row["replacements"]) == 2, "replacement denominator")
    for replacement in row["replacements"]:
        require(text.count(replacement["before"]) == 1, "replacement site missing or repeated")
        text = text.replace(replacement["before"], replacement["after"])
    result = text.encode()
    require(blob(result) == AFTER and digest(result) == row["after_sha256"], "unexpected compatibility postimage")
    return result


def manifest_bytes():
    data = (HERE / "manifest.json").read_bytes()
    manifest = json.loads(data)
    require(digest((HERE / "CountByIntegralChi.patch").read_bytes()) == manifest["patch_sha256"], "patch drift")
    return data, manifest


def apply(stage, original_path, out):
    require(stage != REPO and REPO not in stage.parents, "refusing to alter the repository checkout")
    require(out != stage and stage not in out.parents and not out.exists(), "fresh external receipt directory required")
    require(not any((stage / ".lake/build").rglob("*.olean")), "overlay must precede project elaboration")
    manifest_data, manifest = manifest_bytes()
    # The reviewed overlay itself must have been included in the sealed source.
    relative = (HERE / "manifest.json").relative_to(REPO).as_posix()
    require(subprocess.check_output(["git", "-C", REPO, "show", "HEAD:" + relative]) == manifest_data,
            "uncommitted overlay manifest")
    head = subprocess.check_output(["git", "-C", REPO, "rev-parse", "HEAD"], text=True).strip()
    tree = subprocess.check_output(["git", "-C", REPO, "rev-parse", "HEAD^{tree}"], text=True).strip()
    original_data = original_path.read_bytes()
    original = json.loads(original_data)
    require(original["head"] == head and original["tree"] == tree
            and not original.get("integration_compatibility"), "wrong/already overlaid source receipt")
    require(original["sources"] == tracked_inventory(stage), "stage source drift before overlay")
    require((stage / "lean-toolchain").read_text().strip() == manifest["compiler"], "wrong stage epoch")
    require(subprocess.check_output(["git", "-C", stage / ".lake/packages/mathlib", "rev-parse", "HEAD"],
                                    text=True).strip() == MATHLIB, "wrong Mathlib source")
    preimage = (stage / PATH).read_bytes()
    require(subprocess.check_output(["git", "-C", REPO, "show", "HEAD:" + PATH]) == preimage,
            "historical source differs from reviewed preimage")
    postimage = transform(preimage, manifest)
    out.mkdir(parents=True)
    # Preserve the exact predecessor receipt before changing the disposable stage.
    (out / "source-before.json").write_bytes(original_data)
    (stage / PATH).write_bytes(postimage)
    effective = copy.deepcopy(original)
    effective["sources"][PATH] = digest(postimage)
    effective["integration_compatibility"] = {
        "schema": "STEP4_ANALYTIC_STAGE_COMPATIBILITY_LINK_V1", "manifest_sha256": digest(manifest_data),
        "predecessor_receipt": str(out / "source-before.json"), "predecessor_receipt_sha256": digest(original_data),
        "path": PATH, "before_git_blob": BEFORE, "after_git_blob": AFTER,
        "proof_acceptance": False,
    }
    require(effective["sources"] == tracked_inventory(stage), "unexpected source changed during overlay")
    (out / "source-effective.json").write_text(json.dumps(effective, indent=2, sort_keys=True) + "\n")
    (out / "application.json").write_text(json.dumps({
        "head": head, "tree": tree, "status": "APPLIED_SOURCE_ONLY_UNCOMPILED", "path": PATH,
        "before_git_blob": BEFORE, "after_git_blob": AFTER,
        "manifest_sha256": digest(manifest_data), "effective_receipt_sha256": digest((out / "source-effective.json").read_bytes()),
        "original_receipt_sha256": digest(original_data), "proof_acceptance": False,
    }, indent=2, sort_keys=True) + "\n")
    print(out / "source-effective.json")


def validate_link(record):
    """Authenticate effective versus predecessor inventories without trusting a PASS flag."""
    link = record["integration_compatibility"]
    manifest_data, manifest = manifest_bytes()
    require(link["schema"] == "STEP4_ANALYTIC_STAGE_COMPATIBILITY_LINK_V1"
            and link["manifest_sha256"] == digest(manifest_data)
            and link["path"] == PATH and link["before_git_blob"] == BEFORE
            and link["after_git_blob"] == AFTER and link["proof_acceptance"] is False, "overlay link mismatch")
    original_data = Path(link["predecessor_receipt"]).read_bytes()
    require(digest(original_data) == link["predecessor_receipt_sha256"], "predecessor receipt changed")
    original = json.loads(original_data)
    require(not original.get("integration_compatibility"), "nested overlay is not approved")
    expected = copy.deepcopy(original)
    require(expected["sources"][PATH] == manifest["rows"][0]["before_sha256"], "predecessor source mismatch")
    expected["sources"][PATH] = manifest["rows"][0]["after_sha256"]
    expected["integration_compatibility"] = link
    require(record == expected, "overlay changes unreviewed receipt fields or sources")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", type=Path)
    p.add_argument("source_receipt", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    apply(args.stage.resolve(), args.source_receipt.resolve(), args.out.resolve())

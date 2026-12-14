#!/usr/bin/env python3
"""Expose the function products in CountByIntegralChi and GammaSideChi on a fresh compact stage.

Historical repository source, source locks and original stage receipt stay
unchanged. The effective receipt explicitly identifies this additional overlay.
No compiler success is inferred from patch application.
"""
import argparse
import difflib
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
GAMMA = "Zeta23/ThmE/GammaSideChi.lean"
EDITS = {
    PATH: (BEFORE, AFTER, 2),
    GAMMA: ("07b64e0a553cf16d7498fb2ec52901ec7537d4ab", "ad269b868eabb42ac3f8d42c79358b85cb92992d", 1),
}
MANIFEST_SHA256 = "43888ce122612cfc8ba32b0571a81176707656142b2159b102bbb63f84ebd8b9"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def validate_manifest(manifest):
    require(manifest["schema"] == "STEP4_ANALYTIC_STAGE_COMPATIBILITY_V2"
            and manifest["compiler"] == "leanprover/lean4:v4.35.0"
            and manifest["mathlib_commit"] == MATHLIB
            and manifest["original_sources_changed"] is False
            and manifest["original_source_lock_changed"] is False
            and manifest["proof_acceptance"] is False, "compatibility scope/epoch changed")
    require([r["path"] for r in manifest["rows"]] == list(EDITS)
            and set(manifest["patches"]) == {Path(p).with_suffix(".patch").name for p in EDITS},
            "unexpected compatibility population")
    for row in manifest["rows"]:
        require((row["before_git_blob"], row["after_git_blob"], len(row["replacements"])) == EDITS[row["path"]],
                "unreviewed compatibility identity")


def transform(data, manifest, path=PATH):
    validate_manifest(manifest)
    require(path in EDITS, "unreviewed compatibility path")
    row = next(r for r in manifest["rows"] if r["path"] == path)
    before, after, _ = EDITS[path]
    require(blob(data) == before and digest(data) == row["before_sha256"], "staged preimage mismatch")
    text = data.decode()
    for replacement in row["replacements"]:
        require(text.count(replacement["before"]) == 1, "replacement site missing or repeated")
        text = text.replace(replacement["before"], replacement["after"])
    result = text.encode()
    require(blob(result) == after and digest(result) == row["after_sha256"], "unexpected compatibility postimage")
    patch = "".join(difflib.unified_diff(data.decode().splitlines(True), text.splitlines(True),
                                         "a/" + path, "b/" + path)).encode()
    require(digest(patch) == manifest["patches"][Path(path).with_suffix(".patch").name], "patch delta differs")
    return result


def manifest_bytes():
    data = (HERE / "manifest.json").read_bytes()
    require(digest(data) == MANIFEST_SHA256, "compatibility manifest drift")
    manifest = json.loads(data)
    validate_manifest(manifest)
    for name, expected in manifest["patches"].items():
        require(digest((HERE / name).read_bytes()) == expected, "patch drift")
    return data, manifest


def effective_receipt(original_data, predecessor, manifest):
    """Reconstruct the only permitted inventory and link from the original receipt."""
    expected = json.loads(original_data)
    require("integration_compatibility" not in expected, "nested overlay is not approved")
    changes = []
    for row in manifest["rows"]:
        path = row["path"]
        require(expected["sources"].get(path) == row["before_sha256"], "predecessor source mismatch")
        expected["sources"][path] = row["after_sha256"]
        changes.append({key: row[key] for key in ("path", "before_git_blob", "after_git_blob")})
    expected["integration_compatibility"] = {
        "schema": "STEP4_ANALYTIC_STAGE_COMPATIBILITY_LINK_V2", "manifest_sha256": MANIFEST_SHA256,
        "predecessor_receipt": str(predecessor), "predecessor_receipt_sha256": digest(original_data),
        "changes": changes, "proof_acceptance": False,
    }
    return expected


def apply(stage, original_path, out):
    require(stage != REPO and REPO not in stage.parents, "refusing to alter the repository checkout")
    require(out != stage and stage not in out.parents and not out.exists(), "fresh external receipt directory required")
    require(not any((stage / ".lake/build").rglob("*.olean")), "overlay must precede project elaboration")
    manifest_data, manifest = manifest_bytes()
    for name in ("manifest.json", "apply.py", *manifest["patches"]):
        relative = (HERE / name).relative_to(REPO).as_posix()
        require(subprocess.check_output(["git", "-C", REPO, "show", "HEAD:" + relative]) == (HERE / name).read_bytes(),
                "uncommitted overlay source: " + relative)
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
    # Authenticate both files before modifying either one.
    postimages = {}
    for path in EDITS:
        target = stage / path
        require(target.resolve() == target and target.stat().st_nlink == 1, "linked overlay target")
        preimage = target.read_bytes()
        require(subprocess.check_output(["git", "-C", REPO, "show", "HEAD:" + path]) == preimage,
                "historical source differs from reviewed preimage")
        postimages[path] = transform(preimage, manifest, path)
    effective = effective_receipt(original_data, out / "source-before.json", manifest)
    out.mkdir(parents=True)
    # Preserve the exact predecessor receipt before changing the disposable stage.
    (out / "source-before.json").write_bytes(original_data)
    for path, postimage in postimages.items():
        (stage / path).write_bytes(postimage)
    require(effective["sources"] == tracked_inventory(stage), "unexpected source changed during overlay")
    (out / "source-effective.json").write_text(json.dumps(effective, indent=2, sort_keys=True) + "\n")
    (out / "application.json").write_text(json.dumps({
        "head": head, "tree": tree, "status": "APPLIED_SOURCE_ONLY_UNCOMPILED",
        "changes": effective["integration_compatibility"]["changes"],
        "manifest_sha256": digest(manifest_data), "effective_receipt_sha256": digest((out / "source-effective.json").read_bytes()),
        "original_receipt_sha256": digest(original_data), "proof_acceptance": False,
    }, indent=2, sort_keys=True) + "\n")
    print(out / "source-effective.json")


def validate_link(record, predecessor=None):
    """A repeat host reads its own retained predecessor, never a path from a different host."""
    link = record.get("integration_compatibility")
    require(isinstance(link, dict) and link.get("proof_acceptance") is False, "overlay link missing or invalid")
    _, manifest = manifest_bytes()
    path = Path(link["predecessor_receipt"])
    original_data = (predecessor if predecessor is not None else path).read_bytes()
    require(digest(original_data) == link["predecessor_receipt_sha256"], "predecessor receipt changed")
    expected = effective_receipt(original_data, path, manifest)
    require(record == expected, "overlay changes unreviewed receipt fields or sources")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", type=Path)
    p.add_argument("source_receipt", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    apply(args.stage.resolve(), args.source_receipt.resolve(), args.out.resolve())

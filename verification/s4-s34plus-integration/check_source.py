#!/usr/bin/env python3
"""Check this integration's explicit file inventory; this is not a proof gate."""
import argparse
import hashlib
import json
from pathlib import Path


def fail(message):
    raise SystemExit(message)


def check_file(root, item, path_key, blob_key, hash_key, size_key):
    path = root / item[path_key]
    if not path.is_file():
        fail(f"Missing retained file: {item[path_key]}")
    data = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if (blob, hashlib.sha256(data).hexdigest(), len(data)) != (
        item[blob_key], item[hash_key], item[size_key]
    ):
        fail(f"Source inventory mismatch: {item[path_key]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "SOURCE_RETENTION.json").read_text())
    rows = manifest["rows"]
    if len(rows) != 100 or len({r["path"] for r in rows}) != 100:
        fail("The original 100-path denominator changed")
    if sum(len(r["inputs"]) for r in rows) != 104 or sum(r["collision"] for r in rows) != 4:
        fail("The original 104-postimage/four-collision denominator changed")
    for row in rows:
        check_file(args.root, row, "merged_path", "merged_git_blob", "merged_sha256", "merged_bytes")
    for item in manifest["supplementary_files"]:
        check_file(args.root, item, "path", "git_blob", "sha256", "bytes")
    ledger = json.loads((here / "ORIGINAL_28_UNIT_LEDGER.json").read_text())
    if len(ledger["units"]) != 28 or ledger["owner_counts"] != {"s4": 11, "s34plus": 17}:
        fail("The original 28-unit denominator changed")
    if any(u["integration_qualification"] != "PRESERVED_NO_UNIT_ADMISSION" for u in ledger["units"]):
        fail("This source-only check cannot admit an arithmetic unit")
    frozen = (here / "GenericIndependentExpected.lean").read_bytes()
    wrapper = (here / "GenericIndependentExpectedEnvironment.lean").read_bytes()
    if wrapper != b"import Mathlib.Analysis.Normed.Field.Basic\n" + frozen:
        fail("Supplementary expected-type wrapper changed more than its import environment")
    print(json.dumps({
        "status": "PASS", "scope": "EXACT_SOURCE_INVENTORY_ONLY",
        "original_paths": 100, "original_postimages": 104, "collisions": 4,
        "unchanged_input_postimage_paths": manifest["counts"]["active_paths_matching_an_input_blob"],
        "supplementary_files": len(manifest["supplementary_files"]),
        "original_units_preserved": 28, "supplier_admissions": 0,
        "claim_flags": ["RH_OPEN", "C1_OPEN", "STEP4_INDEPENDENT_SUPPLIER_OPEN"],
        "proof_authority": False,
    }, sort_keys=True))


if __name__ == "__main__":
    main()

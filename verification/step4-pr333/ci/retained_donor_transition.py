"""Check every original donor row through an explicit, exact source transition.

The original archived and active pins remain in the workflow. Four active pins
were already stale at the reviewed predecessor; one additional source receives
the separately reviewed Mathlib compatibility repair. No donor row is waived.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

BASE = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
ARCHIVED = "c96129d922b43a20e2a7bc4d795bb03dc84347e3"
WORKFLOW = ".github/workflows/step4-pr333-orchestrate.yml"
MANIFEST_SHA256 = "5cbdb13a1cc3b9dc77ce927eb8f0d50186b44662dffcdc1f8e6b920298d82ebb"
MANIFEST = Path(__file__).with_name("RETAINED_DONOR_REPAIRS_20261214.json")
SCHEMA = "PR333_RETAINED_DONOR_TRANSITION_V1"
ROW_COUNT = 34


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def rows(raw):
    result = []
    for line in raw.splitlines():
        fields = line.split()
        require(len(fields) == 3 and all(re.fullmatch(r"[0-9a-f]{40}", x) for x in fields[:2]),
                "Malformed retained donor row")
        result.append(tuple(fields))
    require(len(result) == ROW_COUNT and len({r[2] for r in result}) == ROW_COUNT,
            "Retained donor denominator or unique paths differ")
    return result


def original_rows(raw):
    start = b"      - name: Verify exact archived and repaired donor sources\n"
    end = b"      - name: Verify retained M53 donor pins"
    require(raw.count(start) == raw.count(end) == 1, "Original donor workflow structure differs")
    section = raw.split(start, 1)[1].split(end, 1)[0]
    require(section.count(b"<<'PINS'\n") == 1 and section.count(b"\n          PINS") == 1,
            "Original donor inventory boundary differs")
    return rows(section.split(b"<<'PINS'\n", 1)[1].split(b"\n          PINS", 1)[0].decode())


def checked_rows(submitted, original, manifest, read_blob):
    require(submitted == original, "Original donor rows were changed, reordered or omitted")
    require(manifest.get("schema") == SCHEMA and manifest.get("baseline") == BASE
            and manifest.get("archived") == ARCHIVED and manifest.get("workflow") == WORKFLOW
            and manifest.get("scope") == "continuation-m48-m49-tagged-handoff"
            and manifest.get("legacy_row_count") == ROW_COUNT and manifest.get("proof_acceptance") is False,
            "Donor transition identity or disposition differs")
    changes = manifest["transitions"]
    require(len(changes) == 5 and len({r["path"] for r in changes}) == 5,
            "Donor transition census differs")
    indexed = {r["path"]: r for r in changes}
    require(indexed.keys() <= {r[2] for r in original}, "Unknown donor transition path")
    result = []
    for old, prior_pin, path in original:
        base_blob, current_blob = read_blob(BASE, path), read_blob("HEAD", path)
        require(read_blob(ARCHIVED, path) == old, "Archived donor changed: " + path)
        expected = prior_pin
        if path in indexed:
            change = indexed[path]
            require(change["archived_blob"] == old and change["legacy_active_pin"] == prior_pin
                    and change["baseline_blob"] == base_blob,
                    "Donor transition preimage differs: " + path)
            expected = change["current_blob"]
            require(base_blob != prior_pin or expected != base_blob,
                    "Redundant donor transition: " + path)
        else:
            require(base_blob == prior_pin, "Unreviewed stale donor pin: " + path)
        require(current_blob == expected, "Unreviewed donor postimage: " + path)
        result.append({"path": path, "archived_blob": old, "legacy_active_pin": prior_pin,
                       "baseline_blob": base_blob, "current_blob": current_blob})
    return result


def verify(repo, submitted):
    raw = MANIFEST.read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST_SHA256, "Donor transition manifest changed")
    manifest = json.loads(raw)
    historical = git(repo, "show", BASE + ":" + WORKFLOW)
    require(sha256(historical).hexdigest() == manifest["baseline_workflow_sha256"],
            "Original donor workflow bytes differ")
    git(repo, "merge-base", "--is-ancestor", BASE, "HEAD")
    git(repo, "merge-base", "--is-ancestor", ARCHIVED, BASE)
    checked = checked_rows(submitted, original_rows(historical), manifest,
                           lambda ref, path: git(repo, "rev-parse", ref + ":" + path).decode().strip())
    return {"schema": "PR333_RETAINED_DONOR_CHECK_V1", "manifest_sha256": MANIFEST_SHA256,
            "head": git(repo, "rev-parse", "HEAD").decode().strip(),
            "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
            "rows": checked, "status": "PASS_SOURCE_PINS_ONLY", "proof_acceptance": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.out.resolve()
    require(output != repo and repo not in output.parents and not output.exists(),
            "Donor evidence must be new and outside the source checkout")
    report = verify(repo, rows(sys.stdin.read()))
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("RETAINED_DONOR_TRANSITION_PASS_34_ORIGINAL_ROWS")


if __name__ == "__main__":
    main()

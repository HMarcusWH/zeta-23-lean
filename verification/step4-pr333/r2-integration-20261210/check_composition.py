"""Authenticate the Round 2 composition; this gate never accepts Lean proofs."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PREFIX = "verification/step4-pr333/r2-integration-20261210/"
CLAIMS = ["RH_OPEN", "C1_OPEN", "STEP4_INDEPENDENT_SUPPLIER_OPEN"]
DONORS = {
    "R2-01": ("b3ecadd1e20fe65a4b166869eae2575611ef01a9", 3, 0),
    "R2-02": ("2103ea9f22b455a2950ddaef22398a0066af734f", 9, 8),
    "R2-03": ("74d3b799f15f339cff337794e9a50b1a0dbc80e0", 12, 10),
    "R2-04": ("ff60096024524d4025421bf0d8e4e92deddb4214", 3, 3),
    "R2-05": ("b18b3f36621c408fad0c6c5c50f64047c75487a2", 14, 18),
    "R2-06": ("88cd1ebbf061e88ed5ac568dc982dc118b705fe4", 5, 7),
    "R2-07": ("f0139079794441e5a5df73794e0dde5a50ae238b", 8, 10),
    "R2-08": ("4e630d40a2e04853333edddf08c04ae3e0e036f3", 3, 2),
}
# Exact post-composition repair, preserving the original R2 manifest and donors.
# SourceMatch failed in run 48405046095, job 148664870934.
SUCCESSOR_REPAIR_PAIRS = {
    "Zeta23Arithmetic/Research/Step4Compression/S3/ComparisonFormsOfRowPos.lean":
        ("6e56c0ded0c99bba47bef4fe429ef691234f3b5b", "56c1e28f36beed5138eecccd4524f1b6cddde167"),
    "Zeta23Arithmetic/Research/Step4Compression/S3/SourceMatch.lean":
        ("b59f1487277b258bc1f2b930e3423056c3ede86c", "a3e9a3409a29fd479a515f9165fd48e964227f3f"),
    "verification/step4-pr333/integration-20261209/check_integration.py":
        ("237dee90916a3fb5597ad8b8613b6807480b54da", "488c795d2799de184fb3328597287f5acfd1c780"),
}
METADATA_PATH = "verification/step4-pr333/r2-s34plus-20261209/finite_controls.js"
METADATA_PAIR = ("6585ee1482d76cf6a96f9355f07f3861ab9307ca",
                 "4c46ee88d4f1f0e85f3b89124479ba8ebd6b0158")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def validate_manifest(m):
    require(m["schema"] == "PR333_R2_COMPOSITION_INPUTS_V1", "schema differs")
    require(len(m["donors"]) == 8 and
            {d["lane"]: (d["commit"], d["paths"], d["new_theorem_candidates"])
             for d in m["donors"]} == DONORS, "eight exact donor scopes required")
    rows = m["paths"]
    require(len(rows) == len({r["path"] for r in rows}) == 57,
            "57 distinct donor paths required")
    require(Counter(r["lane"] for r in rows) ==
            Counter({k: v[1] for k, v in DONORS.items()}), "lane denominator differs")
    require(all(r["mode"] == "100644" and r["donor"] == DONORS[r["lane"]][0]
                for r in rows), "donor mode or origin differs")
    changed = {r["path"]: (r["donor_blob"], r["accepted_blob"])
               for r in rows if r["donor_blob"] != r["accepted_blob"]}
    require(changed == {METADATA_PATH: METADATA_PAIR}, "unreviewed donor reconciliation")
    require(len(m["reconciliations"]) == 1 and
            m["reconciliations"][0]["path"] == METADATA_PATH and
            (m["reconciliations"][0]["donor_blob"],
             m["reconciliations"][0]["accepted_blob"]) == METADATA_PAIR,
            "reconciliation provenance differs")
    require(len(m["frozen_expected_blobs"]) == 136 and
            set(m["frozen_registry_blobs"]) ==
            {"verification/step4-pr333/" + n + ".json" for n in
             ("ADDED_PATHS", "CANDIDATES", "CONTRACTS",
              "RESEARCH_EXTENSION_CONTRACTS", "SOURCE_LOCK")}, "frozen census differs")
    require((m["original_unit_count"], m["new_theorem_candidates"],
             m["additional_existing_s3_comparisons"]) == (186, 58, 3), "root census differs")
    require(m["claim_flags"] == CLAIMS and m["proof_acceptance"] is False and
            m["independent_supplier_admitted"] is False and m["admission_changed"] is False
            and m["composition_qualification"] == "NOT_EVALUATED",
            "source manifest cannot promote proofs or claims")
    additions = m["integration_added_paths"]
    require(len(additions) == len(set(additions)) and PREFIX + "INPUTS.json" in additions,
            "integration inventory incomplete")
    require(all(p.startswith(PREFIX) or p ==
                ".github/workflows/step4-pr333-r2-composition.yml" for p in additions),
            "unreviewed integration addition")
    require(set(additions).isdisjoint(r["path"] for r in rows), "integration/donor overlap")
    require(m.get("evidence_index") == PREFIX + "EVIDENCE_SOURCES.json" and
            m["evidence_index"] in additions, "evidence index missing from source scope")
    require(len(m["integration_edited_paths"]) == 6 and set(m["integration_edited_paths"]) == {
        "research/RHRC/graph/FILE_CLASSES.json",
        "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json",
        *["research/RHRC/integration/documentation_combined/" + p for p in
          ("STEP4_PUBLICATION_SCOPE.json", "STEP4_SUCCESSOR_SCOPE.json",
           "step4_publication_scope.py", "step4_scope.py")]}, "reviewed framework edits differ")


def validate_postimage(row, raw):
    require(blob(raw) == row["accepted_blob"] and
            hashlib.sha256(raw).hexdigest() == row["sha256"] and len(raw) == row["bytes"],
            "accepted postimage differs: " + row["path"])


def validate_evidence(evidence, manifest):
    require(evidence["schema"] == "PR333_R2_EVIDENCE_SOURCES_V1", "evidence schema differs")
    require(len(evidence["lanes"]) == 8 and
            {r["lane"]: (r["source_commit"], r["source_tree"])
             for r in evidence["lanes"]} ==
            {r["lane"]: (r["commit"], r["tree"]) for r in manifest["donors"]},
            "evidence donor identities differ")
    require(evidence["proof_acceptance"] is False and
            evidence["independent_supplier_admitted"] is False and
            evidence["composed_head_qualification"] == "NOT_EVALUATED" and
            all(r["proof_acceptance_transferred"] is False for r in evidence["lanes"]),
            "historical evidence cannot promote composed proofs")


def inventory(repo, ref):
    result = {}
    for row in git(repo, "ls-tree", "-r", ref).decode().splitlines():
        identity, path = row.split("\t", 1)
        result[path] = tuple(identity.split())
    return result


def validate_delta(m, before, current):
    require(before.keys() <= current.keys(), "composition deleted a prior path")
    added = current.keys() - before.keys()
    expected = {r["path"] for r in m["paths"]} | set(m["integration_added_paths"])
    require(added == expected, "composed addition inventory differs")
    changed = {p for p in before if before[p] != current[p]}
    require(changed == set(m["integration_edited_paths"]) | set(SUCCESSOR_REPAIR_PAIRS),
            "unreviewed existing-source edit or missing exact successor repair")
    for path, (old, new) in SUCCESSOR_REPAIR_PAIRS.items():
        require(before[path] == ("100644", "blob", old) and
                current[path] == ("100644", "blob", new),
                "successor repair blob differs: " + path)
    require(all(current[p][:2] == ("100644", "blob") for p in added | changed),
            "composition contains nonregular source")


def verify(repo, head=None):
    repo = repo.resolve()
    revision = git(repo, "rev-parse", head or "HEAD").decode().strip()
    if head:
        require(revision == git(repo, "rev-parse", "HEAD").decode().strip(),
                "requested source is not checked-out HEAD")
        require(not git(repo, "status", "--porcelain", "--untracked-files=all"),
                "committed-source check requires clean source")
    read = (lambda p: git(repo, "show", revision + ":" + p)) if head else (
        lambda p: (repo / p).read_bytes())
    m = json.loads(read(PREFIX + "INPUTS.json"))
    validate_manifest(m)
    validate_evidence(json.loads(read(m["evidence_index"])), m)
    original = json.loads(read("verification/step4-pr333/integration-20261209/INPUTS.json"))
    require(m["frozen_expected_blobs"] == original["frozen_expected_blobs"] and
            m["frozen_registry_blobs"] == original["frozen_registry_blobs"],
            "frozen inventory differs from the original authenticated integration")
    for identity in [m["common_base"], m["starting_pr_head"], *m["donors"]]:
        require(git(repo, "rev-parse", identity["commit"] + "^{tree}").decode().strip()
                == identity["tree"], "source tree identity differs")
    base = inventory(repo, m["common_base"]["commit"])
    before = inventory(repo, m["starting_pr_head"]["commit"])
    for d in m["donors"]:
        tree = inventory(repo, d["commit"])
        expected = {r["path"] for r in m["paths"] if r["lane"] == d["lane"]}
        require(tree.keys() - base.keys() == expected and
                all(tree[p] == base[p] for p in base), "donor is not its exact additive scope")
        require(expected.isdisjoint(before), "donor collision with live predecessor")
    for row in m["paths"]:
        validate_postimage(row, read(row["path"]))
        require(git(repo, "rev-parse", row["donor"] + ":" + row["path"]).decode().strip()
                == row["donor_blob"], "donor blob differs")
    for field in ("frozen_registry_blobs", "frozen_expected_blobs"):
        for path, want in m[field].items():
            require(blob(read(path)) == want == base[path][2], "frozen contract changed: " + path)
    require(len(json.loads(read("verification/step4-pr333/CONTRACTS.json"))["units"]) == 186,
            "original unit census differs")
    # Registry verifier also authenticates all fixture/candidate bytes and the rigid comparator.
    from generate_probes import validate_registry
    registry = json.loads(read(PREFIX + "SUPPLEMENTAL_ROOTS.json"))
    validate_registry(registry, repo)
    if head:
        validate_delta(m, before, inventory(repo, revision))
        for ancestor in [m["starting_pr_head"]["commit"], *(d["commit"] for d in m["donors"])]:
            git(repo, "merge-base", "--is-ancestor", ancestor, revision)
    return {"schema": "PR333_R2_SOURCE_RECEIPT_V1", "status": "PASS_SOURCE_SCOPE_ONLY",
            "mode": "COMMITTED_HEAD" if head else "WORKING_TREE_PREPARATION",
            "head": revision, "tree": git(repo, "rev-parse", revision + "^{tree}").decode().strip(),
            "donors": 8, "donor_paths": 57, "exact_published_postimages": 56,
            "final_delivered_metadata_reconciliations": 1, "new_theorem_candidates": 58,
            "existing_s3_comparisons": 3, "original_units": 186, "frozen_expectations": 136,
            "proof_acceptance": False, "full_qualification": False,
            "independent_supplier_admitted": False, "canonical_admission": False,
            "claim_flags": CLAIMS}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[2])
    parser.add_argument("--head")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out, repo = args.out.resolve(), args.repo.resolve()
    require(out != repo and repo not in out.parents, "execution evidence must be outside source")
    result = verify(repo, args.head)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

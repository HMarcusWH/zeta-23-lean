"""Authenticate the post-#331 archive and sealed maintenance successor.

Historical source policies and all production Lean source remain unchanged.
This gate grants source-scope authority only; generated freshness and formal
qualification are separate obligations.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

from . import merge_all_scope as integrated
from . import source_scope as combined
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "24895bed922d8a24ed8937c1cac56547260d4ddf"
BASE_TREE = "8ede84c302a7e312f4dc4d6f4de965b57c5ed7e2"
PROOF_MERGE = "a99ea70eecd9529dcede86d63689df701c938886"
PROOF_HEAD = "f2574209fa11244577a78c2c712997f84dd99a2d"
PROOF_TREE = "5d5e3ecec13569b5dd8c57375d5eabc1433fec4e"
ARCHIVE = "f06909c160f3b3ce823cbae57b4219ca0d0b5510"
ARCHIVE_TREE = "7a610d4b421f1e5210c8517126a1d09f84c2cd72"
ARCHIVE_PARENT = "28922c5b9c88d7a94cfed0224f5a6a1d3d829876"
DOCS = "494de6b4a43db49878f00f085d3b8ab8c2a639a6"
DOCS_TREE = "58102c5abc73aad6a71b694512af716bee8d49cf"
POLICY = "research/RHRC/integration/documentation_combined/MAINTENANCE_SCOPE_2026_11_30.json"
POLICY_SHA256 = "881aef47896432a7198628f57382d732560341091c416af7a7396914a2568806"
SCHEMA = "RHRC_POST331_MAINTENANCE_POLICY_V1"
SELF = "research/RHRC/integration/documentation_combined/maintenance_scope.py"
TEST = "research/RHRC/integration/documentation_combined/test_maintenance_scope.py"
RELAY = "research/RHRC/integration/documentation_combined/maintenance_relay.py"
DOC_PATHS = {"AGENTS.md",
    "README.md",
    "docs/AGENT_GUIDE.md",
    "docs/CURRENT_STATE.md",
    "docs/FRAMEWORKS.md",
    "docs/MATHEMATICAL_GLOSSARY.md",
    "docs/PROJECT_GUIDE.md",
    "docs/REPOSITORY_MAP.md",
    "docs/REPRODUCIBILITY.md",
    "docs/RESULTS_AND_FORMALIZATION.md",
    "docs/REUSABLE_COMPONENTS.md",
    "papers/README.md",
    "research/RHRC/DOCUMENTATION_AUTHORITY.md",
    "research/RHRC/README.md",
    "research/RHRC/graph/README.md",
    "research/RHRC/integration/README.md"}
EDITED = {"research/RHRC/integration/documentation_combined/merge_all_scope.py",
    "research/RHRC/graph/FILE_CLASSES.json",
    ".github/workflows/documentation.yml",
    ".github/workflows/native-three-proof-frontier.yml"}
ADDED = {POLICY, SELF, TEST, RELAY}
REGULAR = ("100644", "blob")
ARCHIVE_MANIFEST = "papers/2026-11-29/MANIFEST.json"
ARCHIVE_PATHS = {"papers/2026-11-29/Paper_XXXIII_Compact_Arithmetic_and_Native_Terminal_Closure_v0_2_1_PROOFREAD_CANDIDATE.pdf",
    "papers/2026-11-29/Paper_XXXII_Principal_Character_Arithmetic_Supply_Terminal_Composition_v0_3_1_PROOFREAD_CANDIDATE.pdf",
    "papers/2026-11-29/Paper_XXXIV_Fixed_Twist_Positive_Energy_Zero_Confinement_v1_0_1_PROOFREAD.pdf",
    "papers/2026-11-29/Paper_XXXI_Both_Parity_Power_Comparison_Cofinal_Moment_Slice_Closure_v0_3_1_PROOFREAD.pdf",
    "papers/2026-11-29/Paper_XXXV_Compact_Weil_Tests_Weighted_Literal_Rate_Transfer_v1_0_1_PROOFREAD.pdf",
    "papers/2026-11-29/Paper_XXX_Literal_Prime_Ramp_Normalization_Positive_Energy_Localization_v0_3_1_PROOFREAD.pdf",
    "papers/2026-11-29/MANIFEST.json",
    "papers/2026-11-29/README.md"}


def exact_additions(parent, child, names):
    require(child.keys() == parent.keys() | names and names.isdisjoint(parent),
            "Archive path inventory differs")
    require(all(child[p] == parent[p] for p in parent), "Archive modified protected source")
    require(all(child[p][:2] == REGULAR for p in names), "Archive object mode differs")


def archive_delta(repo):
    for ref, expected in ((BASE, BASE_TREE), (PROOF_MERGE, PROOF_TREE),
                          (PROOF_HEAD, PROOF_TREE), (ARCHIVE, ARCHIVE_TREE),
                          (DOCS, DOCS_TREE)):
        require(combined.value(repo, "rev-parse", ref + "^{tree}") == expected,
                "Pinned maintenance tree differs: " + ref)
    require(combined.value(repo, "show", "-s", "--format=%P", PROOF_MERGE).split()
            == [ARCHIVE_PARENT, PROOF_HEAD], "Proof merge ancestry differs")
    require(combined.value(repo, "show", "-s", "--format=%P", BASE).split()
            == [PROOF_MERGE, ARCHIVE], "Paper merge ancestry differs")
    require(combined.value(repo, "show", "-s", "--format=%P", ARCHIVE) == ARCHIVE_PARENT,
            "Paper archive parent differs")
    require(combined.value(repo, "show", "-s", "--format=%P", DOCS) == BASE,
            "Reviewed documentation parent differs")
    proof, archive, merged = (tree(repo, rev) for rev in (PROOF_MERGE, ARCHIVE, BASE))
    exact_additions(tree(repo, ARCHIVE_PARENT), archive, ARCHIVE_PATHS)
    exact_additions(proof, merged, ARCHIVE_PATHS)
    require(all(merged[p] == archive[p] for p in ARCHIVE_PATHS),
            "Merged archive differs from original uploaded objects")
    data = load_bytes(git(repo, "show", ARCHIVE + ":" + ARCHIVE_MANIFEST))
    entries = data["files"]
    require(data["archive_date"] == "2026-11-29" and len(entries) == data["total_pdf_files"] == 6
            and {e["path"] for e in entries} == {p for p in ARCHIVE_PATHS if p.endswith(".pdf")},
            "Unexpected November 29 manifest population")
    total = 0
    for e in entries:
        path = e["path"]
        raw = git(repo, "cat-file", "blob", merged[path][2])
        require(merged[path][2] == e["git_blob_sha1"] and len(raw) == e["size_bytes"]
                and sha256(raw).hexdigest() == e["sha256"], "Paper bytes differ: " + path)
        total += len(raw)
    require(total == data["total_pdf_bytes"] == 4173559, "Archive byte count differs")
    doc = tree(repo, DOCS)
    require(doc.keys() == merged.keys(), "Documentation added or removed a path")
    require({p for p in merged if merged[p] != doc[p]} == DOC_PATHS,
            "Reviewed documentation scope differs")
    require(all(doc[p][:2] == merged[p][:2] == REGULAR for p in DOC_PATHS),
            "Documentation object mode differs")
    return doc, {"commit": ARCHIVE, "tree": ARCHIVE_TREE, "pdf_count": 6,
                 "total_pdf_bytes": total, "manifest": ARCHIVE_MANIFEST}


def classify_maintenance(doc, current, active, policy, read_blob):
    require(set(policy) == {"schema", "base", "tree", "docs", "docs_tree",
                             "sha256", "validator_template_sha256"}
            and (policy["schema"], policy["base"], policy["tree"], policy["docs"], policy["docs_tree"])
            == (SCHEMA, BASE, BASE_TREE, DOCS, DOCS_TREE), "Maintenance policy identity differs")
    require(set(policy["sha256"]) == EDITED | {TEST, RELAY}, "Maintenance authored seal inventory differs")
    require(EDITED <= doc.keys() and ADDED.isdisjoint(doc)
            and active.isdisjoint(EDITED | ADDED), "Maintenance scope overlaps generated products")
    require(current.keys() == doc.keys() | ADDED, "Maintenance path inventory differs")
    mutable = active - integrated.REGISTERED_SHARDS
    changed = {p for p in doc if doc[p] != current[p]}
    require(changed - mutable == EDITED,
            "Unexpected or protected maintenance change: " + repr(sorted((changed-mutable)^EDITED)))
    require(all(current[p][:2] == REGULAR for p in changed | ADDED),
            "Maintenance source or product mode differs")
    for p, digest in policy["sha256"].items():
        require(re.fullmatch(r"[0-9a-f]{64}", digest)
                and sha256(read_blob(current[p][2])).hexdigest() == digest,
                "Unsealed maintenance source: " + p)
    validator = read_blob(current[SELF][2])
    pin = ('POLICY_SHA256 = "' + POLICY_SHA256 + '"\n').encode("ascii")
    require(validator.count(pin) == 1, "Maintenance validator pin differs")
    template = validator.replace(pin, b'POLICY_SHA256 = "<maintenance-policy-sha256>"\n')
    require(sha256(template).hexdigest() == policy["validator_template_sha256"],
            "Maintenance validator template differs")
    return {"added": sorted(ADDED), "edited": sorted(EDITED), "deleted": [],
            "generated": sorted(changed & mutable)}


def inspect(repo, head):
    git(repo, "merge-base", "--is-ancestor", DOCS, head)
    doc, archive = archive_delta(repo)
    # Re-run the original exact source policy on the original #330 head,
    # rather than granting a new source exception inside the historical gate.
    historical = integrated._inspect_integrated_tree(repo, PROOF_HEAD)
    expected, active, _old_archive = integrated.baseline(repo)
    current = tree(repo, head)
    require(POLICY in current, "Maintenance policy is absent")
    raw = git(repo, "cat-file", "blob", current[POLICY][2])
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Maintenance policy digest differs")
    revised = classify_maintenance(doc, current, active, load_bytes(raw),
                                   lambda blob: git(repo, "cat-file", "blob", blob))
    added = set(historical["delta"]["added"]) | ARCHIVE_PATHS | set(revised["added"])
    edited = (set(historical["delta"]["edited"]) | DOC_PATHS | set(revised["edited"])) - added
    historical.update({
        "checked_commit": head,
        "checked_tree": combined.value(repo, "rev-parse", head + "^{tree}"),
        "path_policy": POLICY_SHA256,
        "maintenance_base": BASE,
        "maintenance_docs": DOCS,
        "november29_archive": archive,
        "delta": {"added": sorted(added), "edited": sorted(edited), "deleted": [],
                  "generated": sorted(p for p in active if current[p] != expected[p])},
    })
    return historical

"""Bind the six-route replay, its historical receipts and reader guides to the proof-guide publication."""

from hashlib import sha256

from . import merge_all_scope as integrated
from . import proof_guide_scope as prior
from . import step4_ci_repair_scope as ci
from .step4_native_continuation_scope import (
    DISPATCHER, GRAPH, PREFIX, REGULAR, blob, git, require, row, value,
)
from ..documentation_2026_11_26.archive_scope import tree
from ..opica_composition.descendant import (
    exact_rule, preserve_documentation_renderer, validate_classification_extension,
)
from ..opica_composition.canonical import load_bytes

SCHEMA = "RHRC_SIX_ROUTE_VERIFICATION_SOURCE_V1"
BASE = "c60de92bdcee566dcf9436fc26fecb2dc8ed09ad"
BASE_TREE = "b85e60d623a9e3172e33091a1738de678e2677da"
PREVIOUS_POLICY = "069e4d38dbc9537b6641137c358cf87e8ad4357e4294ecba4ebd2dea94944a97"
AUTHORED = "0000000000000000000000000000000000000000"
SELF = PREFIX + "rh_six_scope.py"
VERIFY = "verification/rh-six/"
ARCHIVE = VERIFY + "archive/51996539046/"
PINS = {
    DISPATCHER: "2cbea02caae1630e9d75006795f731ef86d59f05198a1c5c592337acbf93d825",
    ARCHIVE + "summary.zip": "93c9827d9a48d13a1f386b430279144b96ed80263093ad411b9033a3c1007cb0",
    ARCHIVE + "index.json": "acf7472cddcbfee559b59c867f8f1092c7bfb2d9ea82a5c00516a53285fa8c3e",
}
CLASSES = {
    "CI_WORKFLOW": [".github/workflows/rh-six-main.yml"],
    "BUILD_CONFIGURATION": [VERIFY + "archive/.gitattributes"],
    "DOCUMENTATION": [VERIFY + "README.md"],
    "RESEARCH_RECEIPT": [ARCHIVE + "summary.zip", ARCHIVE + "index.json"],
    "RESEARCH_EXECUTABLE": [SELF, PREFIX + "test_rh_six_scope.py"] + [
        VERIFY + name for name in (
            "five/main.py", "stage.sh", "nanoda/check.sh", "tensor/run.sh", "tensor/verify.py",
            "seal.py", "summary.py", "test_summary.py", "verify_archive.py", "test_archive.py",
        )
    ],
}
ADDED = frozenset(path for paths in CLASSES.values() for path in paths)
GUIDES = prior.GUIDES | {"PROOFS.md"}
EDITED = GUIDES | {DISPATCHER, GRAPH}


def graph_rules():
    return [exact_rule("rh_six_20261227_" + role.lower(), paths, role, "AUDIT_ONLY")
            for role, paths in CLASSES.items()]


def check_authored(before, current, read):
    require(current.keys() == before.keys() | ADDED and ADDED.isdisjoint(before),
            "Unexpected six-route inventory")
    require({p for p in before if before[p] != current[p]} == EDITED, "Unexpected six-route edits")
    require(all(current[p][:2] == REGULAR for p in ADDED | EDITED), "Nonregular six-route path")
    for path, digest in PINS.items():
        require(sha256(read(current, path)).hexdigest() == digest, "Changed six-route pin: " + path)
    for path in sorted(GUIDES):
        preserve_documentation_renderer(read(current, path), read(before, path), path=path)
    validate_classification_extension(load_bytes(read(current, GRAPH)), load_bytes(read(before, GRAPH)),
                                      graph_rules())


def lineage(head, authored, records, snapshot, read, active):
    """Review each linear amendment against the same parent and require a new seal.

    A correction after graph generation must restore the base products before
    resealing. Publication must preserve the complete final candidate tree.
    """
    base = previous = snapshot(BASE)
    parent, kind, steps = BASE, "base", []
    for commit, *parents in records:
        current = snapshot(commit)
        if kind == "authored":
            require(parents == [parent] and current == {**previous, SELF: sealed}, "Invalid six-route seal")
            kind = "seal"
        elif kind == "seal" and parents == [parent] and current.get(SELF) == previous[SELF]:
            require(integrated.generated_delta(previous, current, active), "Empty graph refresh")
            kind = "generated"
        elif kind in {"seal", "generated"} and parents == [BASE, parent]:
            require(current == previous and commit == head, "Publication changed the candidate")
            kind = "publication"
        else:
            require(parents == [parent] and parent != authored and kind in {"base", "seal", "generated"},
                    "Unexpected six-route parent")
            check_authored(base, current, read)
            sealed = row(ci.seal(read(current, SELF), commit))
            kind = "authored"
        steps.append({"commit": commit, "parents": parents, "kind": kind})
        previous, parent = current, commit
    require(parent == head and kind in {"seal", "generated", "publication"} and
            [s["commit"] for s in steps if s["kind"] == "authored"][-1] == authored,
            "Missing or superseded six-route seal")
    return steps, previous


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed six-route verification")
    git(repo, "merge-base", "--is-ancestor", AUTHORED, head)
    report = prior.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == PREVIOUS_POLICY and report["proof_guide_epoch"] == prior.SCHEMA
            and report["proof_guide_transitions"][-1]["kind"] == "publication"
            and all(report.get(k) is False for k in (
                "proof_acceptance", "canonical_admission", "current_compiler_accepted", "independent_approval"))
            and all(report.get(k) == "OPEN" for k in ("RH", "Step4", "C1")), "Proof-guide parent differs")
    legacy, active, _ = integrated.baseline(repo)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", BASE + ".." + head).splitlines()]
    steps, current = lineage(head, AUTHORED, records, lambda rev: tree(repo, rev),
                             lambda rows, path: blob(repo, rows, path), active)
    added = set(report["delta"]["added"]) | ADDED
    edited = (set(report["delta"]["edited"]) | EDITED) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(blob(repo, current, SELF)).hexdigest(), rh_six_epoch=SCHEMA,
                  rh_six_baseline=BASE, rh_six_authored=AUTHORED, rh_six_transitions=steps,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if current[p] != legacy[p])})
    return report

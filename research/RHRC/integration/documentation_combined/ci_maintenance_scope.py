"""Authenticate the publication of #346 before checking a separate CI-only successor."""

from hashlib import sha256

from . import merge_all_scope as integrated
from . import native_tensor_scope as prior
from . import step4_ci_repair_scope as ci
from .step4_native_continuation_scope import (
    DISPATCHER, GRAPH, PREFIX, REGULAR, blob, require, row, value,
)
from ..documentation_2026_11_26.archive_scope import tree
from ..opica_composition.canonical import load_bytes
from ..opica_composition.descendant import (
    exact_rule, preserve_documentation_renderer, validate_classification_extension,
)

SCHEMA = "RHRC_CI_MAINTENANCE_20261230_V1"
BASE = "f2df1d937f1da73bd216174cf21344da90aeea81"
BASE_TREE = "33f809ec9710cf8abd71d836617972ecba022759"
PREVIOUS_POLICY = "9d98d48b8a5faec3c0aadbe75c6fb63b392870b577fae9f28dce9612ec6ec138"
RETRY = "53ada128cc18383d4890cb8a0c247e8f57004ad8"
RETRY_TREE = "ecb501eda96428ee4450b24c15eac3ef3ea72421"
AUTHORED = "0000000000000000000000000000000000000000"
SELF = PREFIX + "ci_maintenance_scope.py"
STEP4 = ".github/workflows/step4-pr333-orchestrate.yml"
ARCHIVE = "verification/rh-six/archive/52383057227/"
RECEIPTS = {
    ARCHIVE + "summary.zip": "5c149f5a562bac85a655135340b7d84c92c000dd15fa2ebb2d1f3951c0dad598",
    ARCHIVE + "index.json": "f6bd7e6311274fdd844ed5a037353b96157587762412cdbb3cab7f8e00f9af59",
}
CLASSES = {
    "RESEARCH_EXECUTABLE": [
        SELF, PREFIX + "test_ci_maintenance_scope.py", PREFIX + "test_ci_downloads.py",
        "verification/rh-six/verify_seven.py", "verification/rh-six/test_seven.py",
        ".github/actions/opica4-runtime/restore_mathlib.sh",
    ],
    "RESEARCH_RECEIPT": sorted(RECEIPTS),
}
ADDED = frozenset(path for paths in CLASSES.values() for path in paths)
GUIDES = frozenset({
    "README.md", "PROOFS.md", "docs/CURRENT_STATE.md", "docs/REPRODUCIBILITY.md",
    "verification/README.md", "verification/rh-six/README.md",
})
EDITED = GUIDES | {
    DISPATCHER, GRAPH, PREFIX + "test_native_tensor_scope.py",
    ".github/actions/opica4-runtime/action.yml",
    ".github/workflows/documentation.yml",
    ".github/workflows/rhrc.yml",
    ".github/workflows/rhrc_opica.yml",
    ".github/workflows/rhrc_opica_composition.yml",
    ".github/workflows/rhrc_opica_followup.yml",
    ".github/workflows/rhrc_opica_round2.yml",
    ".github/workflows/rhrc_opica_round3.yml",
}


def graph_rules():
    return [exact_rule("ci_maintenance_20261230_" + role.lower(), paths, role, "AUDIT_ONLY")
            for role, paths in CLASSES.items()]


def check_authored(before, current, read):
    require(ADDED.isdisjoint(before) and current.keys() == before.keys() | ADDED,
            "Unexpected CI maintenance path inventory")
    require({p for p in before if current[p] != before[p]} == EDITED, "Unexpected CI maintenance edits")
    require(all(current[p][:2] == REGULAR for p in ADDED | EDITED), "Nonregular CI maintenance path")
    for path, digest in RECEIPTS.items():
        require(sha256(read(current, path)).hexdigest() == digest, "Changed seven-route evidence: " + path)
    for path in GUIDES:
        preserve_documentation_renderer(read(current, path), read(before, path), path=path)
    validate_classification_extension(load_bytes(read(current, GRAPH)), load_bytes(read(before, GRAPH)),
                                      graph_rules())


def lineage(head, authored, records, snapshot, read, active):
    """The retry is already published on the PR branch. Seal the exact edits on top of it."""
    require(len(records) in (3, 4, 5), "Expected retry, reviewed edits, seal, optional graph and merge")
    require(records[0] == [RETRY, BASE] and records[1] == [authored, RETRY],
            "Unexpected maintenance ancestry")
    before, retry, reviewed = (snapshot(rev) for rev in (BASE, RETRY, authored))
    require(retry == {**before, STEP4: REGULAR + ("0b4140b11a69eb7b2007dccd63a94d3f07c6bd05",)},
            "Unexpected Step 4 retry")
    check_authored(retry, reviewed, read)
    sealed = row(ci.seal(read(reviewed, SELF), authored))
    previous, parent = reviewed, authored
    for kind, (commit, *parents) in zip(("seal", "generated", "publication"), records[2:]):
        required = [BASE, parent] if kind == "publication" else [parent]
        require(parents == required, "Unexpected parents for CI " + kind)
        current = snapshot(commit)
        if kind == "seal":
            require(current == {**previous, SELF: sealed}, "CI seal changed reviewed source")
        else:
            ci.check_transition(kind, previous, current, sealed, active)
        previous, parent = current, commit
    require(parent == head, "Disconnected CI maintenance head")
    return previous


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed CI maintenance")
    require(value(repo, "rev-parse", RETRY + "^{tree}") == RETRY_TREE, "Step 4 retry tree differs")
    # Authenticate the old publication at its own head, retaining every historical check.
    report = prior.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == PREVIOUS_POLICY and report["native_tensor_epoch"] == prior.SCHEMA
            and report["native_tensor_transitions"][-1]["kind"] == "publication"
            and all(report.get(k) is False for k in (
                "proof_acceptance", "canonical_admission", "current_compiler_accepted", "independent_approval"))
            and all(report.get(k) == "OPEN" for k in ("RH", "Step4", "C1")), "Native publication differs")
    legacy, active, _ = integrated.baseline(repo)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", BASE + ".." + head).splitlines()]
    current = lineage(head, AUTHORED, records, lambda rev: tree(repo, rev),
                      lambda rows, path: blob(repo, rows, path), active)
    added = set(report["delta"]["added"]) | ADDED
    edited = (set(report["delta"]["edited"]) | EDITED | {STEP4}) - added
    steps = [{"commit": c, "parents": ps, "kind": k} for (c, *ps), k in
             zip(records, ("retry", "authored", "seal", "generated", "publication"))]
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(blob(repo, current, SELF)).hexdigest(),
                  ci_maintenance_epoch=SCHEMA, ci_maintenance_baseline=BASE,
                  ci_maintenance_authored=AUTHORED, ci_maintenance_transitions=steps,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if current[p] != legacy[p])})
    return report

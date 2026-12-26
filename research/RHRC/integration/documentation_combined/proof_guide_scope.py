"""Authenticate the proof guide against the published S5 source and evidence."""

from hashlib import sha256

from . import merge_all_scope as integrated
from . import s5_transfer_scope as prior
from . import step4_ci_repair_scope as ci
from .step4_native_continuation_scope import (
    DISPATCHER, GRAPH, PREFIX, REGULAR, blob, git, require, row, value,
)
from ..documentation_2026_11_26.archive_scope import tree
from ..opica_composition.descendant import preserve_documentation_renderer

SCHEMA = "RHRC_PROOF_GUIDE_SOURCE_V1"
BASE = "978c13eba5d90393bda7071be921db06e11614d3"
BASE_TREE = "6a902ed6fe2ad2dd31c6510568ee4240a45b7dbd"
PREVIOUS_POLICY = "b19109a69303c407686f6ee3a1a50b87d517dc0ba4aaed88a64487f60c2e7fa3"
AUTHORED = "0000000000000000000000000000000000000000"
CONTROLS = {
    DISPATCHER: "fe7f431fd49022d80ffdea870743a860f0483aac34432932dd9c57dfa25b2523",
    GRAPH: "dfe68fc47d4f9bcc9fa8be29dc76cf813f3366263c8e95a28dd49c37eeda5b9e",
}
SELF = PREFIX + "proof_guide_scope.py"
ADDED = frozenset({"PROOFS.md", SELF, PREFIX + "test_proof_guide_scope.py"})
GUIDES = frozenset({
    "README.md", "docs/CURRENT_STATE.md", "docs/PROJECT_GUIDE.md",
    "docs/REPRODUCIBILITY.md", "docs/RESULTS_AND_FORMALIZATION.md", "docs/REPOSITORY_MAP.md",
    "verification/README.md", "research/S5Transfer/README.md",
})
EDITED = GUIDES | frozenset(CONTROLS)


def check_authored(parents, before, after):
    require(parents == [BASE], "Proof guide requires the published S5 parent")
    require(before.keys() <= after.keys() and after.keys() - before.keys() == ADDED,
            "Unexpected proof guide inventory")
    require({p for p in before if before[p] != after[p]} == EDITED, "Unexpected proof guide edits")
    require(all(after[p][:2] == REGULAR for p in ADDED | EDITED), "Nonregular proof guide path")


def commit_sequence(authored, head, records):
    previous, steps = authored, []
    for commit, *parents in records:
        if not steps:
            require(parents == [authored], "The proof guide requires an immediate seal")
            kind = "seal"
        elif parents == [previous]:
            require(steps[-1]["kind"] == "seal", "Unexpected canonical refresh")
            kind = "generated"
        else:
            require(steps[-1]["kind"] in {"seal", "generated"} and parents == [BASE, previous],
                    "Wrong proof guide publication parents")
            kind = "publication"
        steps.append({"commit": commit, "parents": parents, "kind": kind})
        previous = commit
    require(steps and previous == head, "Missing proof guide seal or disconnected head")
    return steps


def check_transition(kind, previous, current, sealed_row, active):
    if kind == "seal":
        require(current == {**previous, SELF: sealed_row}, "Proof guide seal changed reviewed source")
    else:
        ci.check_transition(kind, previous, current, sealed_row, active)


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed proof guide")
    git(repo, "merge-base", "--is-ancestor", AUTHORED, head)
    before, previous = tree(repo, BASE), tree(repo, AUTHORED)
    check_authored(value(repo, "show", "-s", "--format=%P", AUTHORED).split(), before, previous)
    for path, digest in CONTROLS.items():
        require(sha256(blob(repo, previous, path)).hexdigest() == digest,
                "Unreviewed proof guide control: " + path)
    for path in sorted(GUIDES):
        preserve_documentation_renderer(blob(repo, previous, path), blob(repo, before, path), path=path)
    sealed = ci.seal(blob(repo, previous, SELF), AUTHORED)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", AUTHORED + ".." + head).splitlines()]
    steps = commit_sequence(AUTHORED, head, records)
    legacy, active, _ = integrated.baseline(repo)
    for step in steps:
        current = tree(repo, step["commit"])
        check_transition(step["kind"], previous, current, row(sealed), active)
        previous = current

    report = prior.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == PREVIOUS_POLICY and report["s5_transfer_epoch"] == prior.SCHEMA
            and report["s5_transfer_transitions"][-1]["kind"] == "publication"
            and all(report.get(k) is False for k in (
                "proof_acceptance", "canonical_admission", "current_compiler_accepted", "independent_approval"))
            and all(report.get(k) == "OPEN" for k in ("RH", "Step4", "C1")), "S5 publication scope differs")
    added = set(report["delta"]["added"]) | ADDED
    edited = (set(report["delta"]["edited"]) | EDITED) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(sealed).hexdigest(), proof_guide_epoch=SCHEMA,
                  proof_guide_baseline=BASE, proof_guide_authored=AUTHORED, proof_guide_transitions=steps,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if previous[p] != legacy[p])})
    return report

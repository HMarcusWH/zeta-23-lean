"""Bind the #341 CI repair to its reviewed source, generated child and publication."""

from hashlib import sha256
import re

from . import merge_all_scope as integrated
from . import step4_native_continuation_scope as prior
from .step4_native_continuation_scope import PREFIX, REGULAR, blob, git, require, row, value
from ..documentation_2026_11_26.archive_scope import tree

BASE = "c69804f399839dec6ea972bca4a7b0cab49d9092"
BASE_TREE = "a78fe6e1510760dbd7b71772c446ec47ca0203b1"
PUBLICATION_BASE = "ea9772aebc3abed9c655dfa9068ad52c26a3e3ee"
# The first commit contains the exact reviewed changes including this template.
# Its single-child seal substitutes only the commit ID below.
AUTHORED = "a97acb8eeca77d7ce1bd5d5fd402b39abdcaf0ec"
SCHEMA = "RHRC_STEP4_NATIVE_CI_REPAIR_V1"
SELF = PREFIX + "step4_ci_repair_scope.py"
ADDED = frozenset({
    SELF, PREFIX + "test_step4_ci_repair_scope.py", PREFIX + "test_step4_ci_guards.py",
    PREFIX + "check_round8_publication.py", PREFIX + "test_round8_publication.py",
    "docs/round8-reader-errata.md", ".github/workflows/step4-pr341-canonical.yml",
})
EDITED = frozenset({
    prior.DISPATCHER, prior.GRAPH, ".github/workflows/documentation.yml",
    ".github/workflows/step4-pr340-research.yml",
    ".github/workflows/step4-composition-v2-research.yml",
})


def check_authored(parents, before, after):
    require(parents == [BASE], "CI repair must descend directly from the native continuation")
    require(after.keys() - before.keys() == ADDED and before.keys() <= after.keys(),
            "CI repair added or removed unexpected paths")
    require({p for p in before if before[p] != after[p]} == EDITED, "Unexpected CI repair edits")
    require(all(after[p][:2] == REGULAR for p in ADDED | EDITED), "Nonregular CI repair path")


def seal(template, authored):
    marker = b'AUTHORED = "' + b'0' * 40 + b'"'
    require(template.count(marker) == 1 and re.fullmatch("[0-9a-f]{40}", authored)
            and authored != "0" * 40, "Invalid CI repair seal")
    return template.replace(marker, b'AUTHORED = "' + authored.encode("ascii") + b'"')


def commit_sequence(authored, head, records):
    previous, steps = authored, []
    for commit, *parents in records:
        if not steps:
            require(parents == [authored], "The CI seal must be the first child")
            kind = "seal"
        elif parents == [previous]:
            require(steps[-1]["kind"] == "seal", "Repeated or post-publication generation")
            kind = "generated"
        else:
            require(steps[-1]["kind"] == "generated" and parents == [PUBLICATION_BASE, previous],
                    "Publication requires the reviewed main and generated candidate in order")
            kind = "publication"
        steps.append({"commit": commit, "parents": parents, "kind": kind})
        previous = commit
    require(steps and previous == head, "Missing CI repair seal or disconnected head")
    return steps


def check_transition(kind, previous, current, sealed_row, active):
    if kind == "seal":
        require(current == {**previous, SELF: sealed_row}, "CI seal changed reviewed source")
    elif kind == "generated":
        require(integrated.generated_delta(previous, current, active), "Empty canonical refresh")
    else:
        require(kind == "publication" and current == previous, "Publication changed candidate tree")


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed CI repair")
    git(repo, "merge-base", "--is-ancestor", AUTHORED, head)
    git(repo, "merge-base", "--is-ancestor", PUBLICATION_BASE, BASE)
    report = prior.inspect(repo, BASE)
    require(report["checked_tree"] == BASE_TREE and report["continuation_seal_commit"] == BASE
            and report["path_policy"] == prior.POLICY_SHA256
            and all(report.get(k) is False for k in (
                "proof_acceptance", "step4_proof_acceptance", "current_compiler_accepted",
                "canonical_admission", "independent_approval", "full_round8_proof_complete"))
            and all(report.get(k) == "OPEN" for k in ("RH", "C1", "Step4")),
            "Missing nonaccepting native continuation")
    legacy, active, _ = integrated.baseline(repo)
    before, previous = tree(repo, BASE), tree(repo, AUTHORED)
    check_authored(value(repo, "show", "-s", "--format=%P", AUTHORED).split(), before, previous)
    sealed = seal(blob(repo, previous, SELF), AUTHORED)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", AUTHORED + ".." + head).splitlines()]
    steps = commit_sequence(AUTHORED, head, records)
    for step in steps:
        current = tree(repo, step["commit"])
        check_transition(step["kind"], previous, current, row(sealed), active)
        previous = current

    added = set(report["delta"]["added"]) | ADDED
    edited = (set(report["delta"]["edited"]) | EDITED) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(sealed).hexdigest(), ci_repair_epoch=SCHEMA,
                  ci_repair_baseline=BASE, ci_repair_authored=AUTHORED, ci_repair_transitions=steps,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if previous[p] != legacy[p])})
    return report

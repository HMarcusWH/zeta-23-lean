"""An exact successor for the Round 4 archive reader on the qualified PR 341 tree."""

from hashlib import sha256

from . import merge_all_scope as integrated
from . import step4_ci_repair_scope as prior
from .step4_native_continuation_scope import PREFIX, REGULAR, blob, git, require, row, value
from ..documentation_2026_11_26.archive_scope import tree

BASE = "89af0fdf0049086224ba67548c8889fc1aa911bb"
BASE_TREE = "e6aea6a0a8b1438154149f1af8394c46d979f377"
PREVIOUS_SEAL = "fd7843bdab018c1f8285ddbe707397af82d80560"
PREVIOUS_POLICY = "7e3be6867ba3bc5d8ef5b4bc38aeadd406eed97ba819d246328aa0cb21b2805a"
AUTHORED = "0000000000000000000000000000000000000000"
SCHEMA = "RHRC_STEP4_OPICA_RECEIPT_REPAIR_V1"
SELF = PREFIX + "step4_opica_receipt_scope.py"
EDITED = frozenset({
    PREFIX + "merge_all_scope.py", PREFIX + "test_step4_ci_guards.py",
    PREFIX + "test_step4_ci_repair_scope.py", "research/RHRC/graph/FILE_CLASSES.json",
    "research/RHRC/integration/opica_composition/cli.py",
    ".github/workflows/step4-pr341-canonical.yml",
})


def check_authored(parents, before, after):
    require(parents == [BASE], "Receipt repair must descend from the reviewed generated tree")
    require(after.keys() - before.keys() == {SELF} and before.keys() <= after.keys(),
            "Unexpected receipt repair inventory")
    require({p for p in before if before[p] != after[p]} == EDITED,
            "Receipt repair edits differ")
    require(all(after[p][:2] == REGULAR for p in EDITED | {SELF}), "Nonregular receipt repair path")


def check_transition(kind, previous, current, sealed_row, active):
    if kind == "seal":
        require(current == {**previous, SELF: sealed_row}, "Receipt seal changed reviewed source")
    else:
        prior.check_transition(kind, previous, current, sealed_row, active)


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed receipt repair")
    git(repo, "merge-base", "--is-ancestor", AUTHORED, head)
    report = prior.inspect(repo, BASE)
    require(report["checked_tree"] == BASE_TREE and report["path_policy"] == PREVIOUS_POLICY
            and report["ci_repair_epoch"] == prior.SCHEMA
            and [(step["kind"], step["commit"]) for step in report["ci_repair_transitions"]]
            == [("seal", PREVIOUS_SEAL), ("generated", BASE)], "Original repair evidence differs")
    legacy, active, _ = integrated.baseline(repo)
    before, previous = tree(repo, BASE), tree(repo, AUTHORED)
    check_authored(value(repo, "show", "-s", "--format=%P", AUTHORED).split(), before, previous)
    sealed = prior.seal(blob(repo, previous, SELF), AUTHORED)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", AUTHORED + ".." + head).splitlines()]
    steps = prior.commit_sequence(AUTHORED, head, records)
    for step in steps:
        current = tree(repo, step["commit"])
        check_transition(step["kind"], previous, current, row(sealed), active)
        previous = current

    added = set(report["delta"]["added"]) | {SELF}
    edited = (set(report["delta"]["edited"]) | EDITED) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(sealed).hexdigest(), receipt_repair_epoch=SCHEMA,
                  receipt_repair_baseline=BASE, receipt_repair_authored=AUTHORED,
                  receipt_repair_transitions=steps,
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if previous[p] != legacy[p])})
    return report

"""An exact successor for the Round 4 archive reader on the qualified PR 341 tree."""

from hashlib import sha256
import subprocess

from . import merge_all_scope as integrated
from . import step4_ci_repair_scope as prior
from .step4_native_continuation_scope import PREFIX, REGULAR, blob, git, require, row, value
from ..documentation_2026_11_26.archive_scope import tree

BASE = "89af0fdf0049086224ba67548c8889fc1aa911bb"
BASE_TREE = "e6aea6a0a8b1438154149f1af8394c46d979f377"
PREVIOUS_SEAL = "fd7843bdab018c1f8285ddbe707397af82d80560"
PREVIOUS_POLICY = "7e3be6867ba3bc5d8ef5b4bc38aeadd406eed97ba819d246328aa0cb21b2805a"
AUTHORED = "beec8dcef75071cda6dc71b13a17ae0af6980878"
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


def inspect_receipt(repo, head):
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

# Preserve the complete archive-reader lineage before admitting the period repair.
PERIOD_BASE = "6ac0d1b41d77f40bc446dd6c17273e24cb218457"
PERIOD_AUTHORED = "f8d126b9c002be96714cbef333684ce5ac381bc7"
PERIOD_V1_SCHEMA = "RHRC_STEP4_PERIOD_REPLAY_V1"
PERIOD_EDITS = frozenset({
    SELF, PREFIX + "test_step4_ci_repair_scope.py",
    "verification/step4-pr333/replay_execution.py",
    "verification/step4-pr333/replay_intake_transition.py",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean",
    ".github/workflows/step4-pr341-canonical.yml",
})


# The second pass starts at the generated V1 tree. Keep the two contracts
# distinct, including their source inventories and their seal-only children.
PERIOD_V2_BASE = "acae20522c6194f331d6a83fd6e79174afb25f9f"
PERIOD_V2_AUTHORED = "f53669295f4484c6a28e87bc0e2389a4b25c413d"
PERIOD_V2_SCHEMA = "RHRC_STEP4_PERIOD_REPLAY_V2"
PERIOD_V2_EDITS = frozenset({
    SELF, PREFIX + "test_step4_ci_repair_scope.py",
    "verification/step4-pr333/replay_intake_transition.py",
    "verification/step4-pr333/test_replay_intake_transition.py",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53Handoff.lean",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean",
})

# V3 starts only after the reviewed V2 seal and its generated child.
PERIOD_V3_BASE = "77e705cddb6cde8d29e1888fd1dac6fc9fb7b966"
PERIOD_V3_AUTHORED = "18ee0c474492a1ed6230d256c54926e33ccfa3e4"
PERIOD_V3_SCHEMA = "RHRC_STEP4_PERIOD_REPLAY_V3"
PERIOD_V3_EDITS = frozenset({
    SELF, PREFIX + "test_step4_ci_repair_scope.py",
    "verification/step4-pr333/replay_intake_transition.py",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean",
})

# V4 adds independent checks only after the generated V3 proof repair.
PERIOD_V4_BASE = "279598484d0934b70af7d85bdbecb607520e25d7"
PERIOD_V4_AUTHORED = "0000000000000000000000000000000000000000"
PERIOD_SCHEMA = "RHRC_STEP4_PERIOD_REPLAY_V4"
PERIOD_V4_ADDED = frozenset({"verification/round8_native_audit.py"})
PERIOD_V4_EDITS = frozenset({
    SELF, PREFIX + "test_step4_ci_repair_scope.py",
    "verification/step4-pr333/replay_execution.py",
    "verification/step4-pr333/test_replay_intake_transition.py",
    ".github/scripts/build_telemetry.py",
    ".github/workflows/step4-round8-native-foundations.yml",
    ".github/workflows/step4-round8-native-continuation.yml",
    "research/RHRC/graph/FILE_CLASSES.json",
})
PERIOD_INVENTORIES = {
    PERIOD_BASE: PERIOD_EDITS,
    PERIOD_V2_BASE: PERIOD_V2_EDITS,
    PERIOD_V3_BASE: PERIOD_V3_EDITS,
    PERIOD_V4_BASE: PERIOD_V4_EDITS,
}


def check_period_edits(parents, before, after, *, base=PERIOD_BASE):
    added = PERIOD_V4_ADDED if base == PERIOD_V4_BASE else frozenset()
    require(base in PERIOD_INVENTORIES and parents == [base]
            and not added.intersection(before) and before.keys() | added == after.keys(),
            "Period replay parent or inventory differs")
    edits = PERIOD_INVENTORIES[base]
    require({p for p in before if before[p] != after[p]} == edits
            and all(after[p][:2] == REGULAR for p in edits | added), "Period replay edits differ")


def inspect_period(repo, head, report, base, authored, schema):
    require(authored != "0" * 40, "Unsealed period replay repair")
    git(repo, "merge-base", "--is-ancestor", authored, head)
    before, previous = tree(repo, base), tree(repo, authored)
    check_period_edits(value(repo, "show", "-s", "--format=%P", authored).split(),
                       before, previous, base=base)
    sealed = prior.seal(blob(repo, previous, SELF), authored)
    legacy, active, _ = integrated.baseline(repo)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", authored + ".." + head).splitlines()]
    steps = prior.commit_sequence(authored, head, records)
    for step in steps:
        current = tree(repo, step["commit"])
        check_transition(step["kind"], previous, current, row(sealed), active)
        previous = current
    delta = report["delta"]
    delta["added"] = sorted(set(delta["added"]) | (previous.keys() - before.keys()))
    edited = {p for p in before if before[p] != previous[p] and p not in active}
    delta["edited"] = sorted((set(delta["edited"]) | edited) - set(delta["added"]))
    delta["generated"] = sorted(p for p in active if previous[p] != legacy[p])
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(sealed).hexdigest(), period_repair_epoch=schema,
                  period_repair_baseline=base, period_repair_authored=authored,
                  period_repair_transitions=steps)
    return report


def descendant(repo, base, head):
    result = subprocess.run(
        ["git", "--no-replace-objects", "-C", str(repo), "merge-base", "--is-ancestor",
         base, head], capture_output=True)
    require(result.returncode in (0, 1), "Cannot authenticate period replay ancestry")
    return head != base and result.returncode == 0


def inspect(repo, head):
    if not descendant(repo, PERIOD_BASE, head):
        return inspect_receipt(repo, head)
    report = inspect_receipt(repo, PERIOD_BASE)
    require(report["receipt_repair_transitions"][-1]["kind"] == "generated",
            "Period replay requires the generated archive-reader baseline")
    # Each predecessor must end at its exact generated child. Preserve its
    # evidence before inspect_period records the next epoch in the report.
    for version, base, authored, schema, seal, generated in (
        ("v1", PERIOD_BASE, PERIOD_AUTHORED, PERIOD_V1_SCHEMA,
         "225323f54a1b750fcbc642261d77af4072fea5a1", PERIOD_V2_BASE),
        ("v2", PERIOD_V2_BASE, PERIOD_V2_AUTHORED, PERIOD_V2_SCHEMA,
         "4f0d04e94eb7a28c6ace5c9a7ee5516b574fd5df", PERIOD_V3_BASE),
        ("v3", PERIOD_V3_BASE, PERIOD_V3_AUTHORED, PERIOD_V3_SCHEMA,
         "e03fbaa75da4442228a485f54d8c3346322eec4d", PERIOD_V4_BASE),
    ):
        if not descendant(repo, generated, head):
            return inspect_period(repo, head, report, base, authored, schema)
        inspect_period(repo, generated, report, base, authored, schema)
        steps = report["period_repair_transitions"]
        require([(step["kind"], step["commit"]) for step in steps] ==
                [("seal", seal), ("generated", generated)],
                f"Period replay requires the reviewed {version} seal and generation")
        report[f"period_{version}_transitions"] = steps
    return inspect_period(repo, head, report, PERIOD_V4_BASE, PERIOD_V4_AUTHORED, PERIOD_SCHEMA)

"""Preserve the S5 transfer, its reader update and an optional graph refresh.

The source seal covers the isolated build as research material. Its compiler
evidence and the root project's admission decisions retain their own scopes.
"""

from hashlib import sha256

from . import merge_all_scope as integrated
from . import step4_ci_repair_scope as ci
from . import step4_opica_receipt_scope as prior
from .step4_native_continuation_scope import (
    DISPATCHER, GRAPH, PREFIX, REGULAR, blob, classification_rules, classify, git, require, row, value,
)
from ..documentation_2026_11_26.archive_scope import tree
from ..opica_composition.canonical import load_bytes
from ..opica_composition.descendant import preserve_agent_instructions, preserve_documentation_renderer

SCHEMA = "RHRC_S5_TRANSFER_SOURCE_V1"
PUBLICATION_BASE = "cabedaba3501a3aabae2c39324dec284e6f44c65"
PUBLICATION_TREE = "3066c5d040038c0be19d0d227c1cc8d5b01ce4bc"
PREVIOUS_POLICY = "203c9a25848bb3f074f140abc0f145ebe1ff0e9e5d8b49d1134dbb8d13a1706e"
BASE = "b22fb725c4956d3a2bf23e2f3bd744fbfbc0ff0f"
BASE_TREE = "ce5db838a1ccaac3268b0f000e934ac4741c5aca"
AUTHORED = "ecf54691fb8f1d96c5c8244cd1a19ce44c6b0150"
DISPATCHER_SHA256 = "04418b27cbeb08a3ea684b9584461798a3504fcfedff3fcddd1fa4679339c987"
SELF = PREFIX + "s5_transfer_scope.py"
ADDED = frozenset({SELF, PREFIX + "test_s5_transfer_scope.py"})
GUIDES = frozenset({
    "README.md", "AGENTS.md", "AUDIT.md", "FORK_NOTES.md",
    "docs/CURRENT_STATE.md", "docs/PROJECT_GUIDE.md", "docs/RESULTS_AND_FORMALIZATION.md",
    "docs/REPRODUCIBILITY.md", "docs/REPOSITORY_MAP.md", "docs/FRAMEWORKS.md",
    "docs/REUSABLE_COMPONENTS.md", "docs/AGENT_GUIDE.md", "docs/EXAMPLES.md",
    "docs/MATHEMATICAL_GLOSSARY.md", "research/RHRC/CURRENT_RESEARCH_PLAN.md",
    "research/RHRC/README.md", "research/RHRC/DOCUMENTATION_AUTHORITY.md",
    "research/RHRC/integration/README.md", "research/RHRC/graph/README.md",
    "papers/README.md", "verification/README.md", "research/S5Transfer/README.md",
})
EDITED = GUIDES | {DISPATCHER, GRAPH}


def check_authored(parents, before, after):
    require(parents == [BASE], "S5 reader update requires the exact transfer parent")
    require(before.keys() <= after.keys() and after.keys() - before.keys() == ADDED,
            "Unexpected S5 reader inventory")
    require({p for p in before if before[p] != after[p]} == EDITED, "Unexpected S5 source edit")
    require(all(after[p][:2] == REGULAR for p in ADDED | EDITED), "Nonregular S5 reader path")


def check_preservation(repo, original, before, after):
    transfer = before.keys() - original.keys()
    require(len(transfer) == 1074 and all(p.startswith("research/S5Transfer/") and
            before[p][:2] == REGULAR for p in transfer)
            and all(before.get(p) == r for p, r in original.items()), "S5 transfer differs")
    require(sha256(blob(repo, after, DISPATCHER)).hexdigest() == DISPATCHER_SHA256,
            "S5 dispatcher differs")
    for path in sorted(GUIDES):
        old, new = blob(repo, before, path), blob(repo, after, path)
        preserve_documentation_renderer(new, old, path=path)
        if path == "AGENTS.md":
            preserve_agent_instructions(new, old)
    old_rules = classification_rules(load_bytes(blob(repo, before, GRAPH)))
    new_rules = classification_rules(load_bytes(blob(repo, after, GRAPH)))
    for path in original:
        require(classify(old_rules, path) == classify(new_rules, path),
                "S5 rule reclassified historical source: " + path)
    return transfer


def commit_sequence(authored, head, records):
    previous, steps = authored, []
    for commit, *parents in records:
        if not steps:
            require(parents == [authored], "S5 seal must be the first child")
            kind = "seal"
        elif parents == [previous]:
            require(steps[-1]["kind"] == "seal", "Repeated or post-publication S5 generation")
            kind = "generated"
        else:
            require(steps[-1]["kind"] in {"seal", "generated"} and
                    parents == [PUBLICATION_BASE, previous], "Wrong S5 publication parents")
            kind = "publication"
        steps.append({"commit": commit, "parents": parents, "kind": kind})
        previous = commit
    require(steps and previous == head, "Missing S5 seal or disconnected head")
    return steps


def check_transition(kind, previous, current, sealed_row, active):
    if kind == "seal":
        require(current == {**previous, SELF: sealed_row}, "S5 seal changed reviewed source")
    else:
        ci.check_transition(kind, previous, current, sealed_row, active)


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed S5 transfer")
    git(repo, "merge-base", "--is-ancestor", AUTHORED, head)
    git(repo, "merge-base", "--is-ancestor", PUBLICATION_BASE, BASE)
    require(value(repo, "rev-parse", BASE + "^{tree}") == BASE_TREE, "S5 transfer tree differs")
    report = prior.inspect(repo, PUBLICATION_BASE)
    require(report["checked_commit"] == PUBLICATION_BASE and report["checked_tree"] == PUBLICATION_TREE
            and report["path_policy"] == PREVIOUS_POLICY and report["period_repair_epoch"] == prior.PERIOD_SCHEMA
            and report["period_repair_transitions"][-1]["kind"] == "publication"
            and all(report.get(k) is False for k in (
                "proof_acceptance", "canonical_admission", "current_compiler_accepted", "independent_approval"))
            and all(report.get(k) == "OPEN" for k in ("RH", "Step4", "C1")), "S5 parent scope differs")
    before, previous = tree(repo, BASE), tree(repo, AUTHORED)
    check_authored(value(repo, "show", "-s", "--format=%P", AUTHORED).split(), before, previous)
    transfer = check_preservation(repo, tree(repo, PUBLICATION_BASE), before, previous)
    sealed = ci.seal(blob(repo, previous, SELF), AUTHORED)
    legacy, active, _ = integrated.baseline(repo)
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", AUTHORED + ".." + head).splitlines()]
    steps = commit_sequence(AUTHORED, head, records)
    for step in steps:
        current = tree(repo, step["commit"])
        check_transition(step["kind"], previous, current, row(sealed), active)
        previous = current
    added = set(report["delta"]["added"]) | transfer | ADDED
    edited = (set(report["delta"]["edited"]) | EDITED) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=sha256(sealed).hexdigest(), s5_transfer_epoch=SCHEMA,
                  s5_transfer_baseline=BASE, s5_transfer_authored=AUTHORED, s5_transfer_transitions=steps,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if previous[p] != legacy[p])})
    return report

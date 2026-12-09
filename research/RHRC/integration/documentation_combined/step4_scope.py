"""Bind a reviewed Step 4 successor without changing the historical MSM V8 seal."""

import argparse
from hashlib import sha256
from pathlib import Path
import re

from ..opica_composition.canonical import canonical_bytes, load_bytes, require


BASE = "a8f2c5930e79a26657fffeabb6833f68ba0d917b"
BASE_TREE = "9d20fb60fd48d0645dce3ba6ea985081c782ae8e"
STACK = "c96129d922b43a20e2a7bc4d795bb03dc84347e3"
STACK_TREE = "70cb5761449218d2c1b42ad77f5d224218242794"

PREFIX = "research/RHRC/integration/documentation_combined/"
DISPATCHER = PREFIX + "merge_all_scope.py"
SELF = PREFIX + "step4_scope.py"
POLICY = PREFIX + "STEP4_SUCCESSOR_SCOPE.json"
SCHEMA = "RHRC_STEP4_SUCCESSOR_SOURCE_SCOPE_V1"
UNSEALED = "0" * 64
POLICY_SHA256 = "35ab998af3e0650d68613bada6089b86897a47ba8cee6f54681ed8f5b0784b8c"
REGULAR = ("100644", "blob")

FRAMEWORK_ADDITIONS = {
    SELF,
    PREFIX + "test_step4_scope.py",
    "research/RHRC/graph/tests/test_step4_scope.py",
}
FRAMEWORK_EDITS = {
    DISPATCHER,
    ".github/workflows/documentation.yml",
    ".github/workflows/rhrc_opica_followup.yml",
    ".github/workflows/step4-pr333-intake.yml",
    ".github/workflows/step4-pr333-orchestrate.yml",
    "research/RHRC/graph/FILE_CLASSES.json",
    "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json",
    "research/RHRC/graph/build.py",
    "research/RHRC/graph/tests/test_semantic_closure.py",
    "research/RHRC/integration/opica_composition/qualification.py",
}
CANDIDATE_PREFIXES = ("Zeta23/Step4Compression/", "Zeta23Arithmetic/Research/Step4Compression/")
VERIFICATION_PREFIX = "verification/step4-pr333/"
REVIEWED_EXPECTED_REPAIRS = {
    VERIFICATION_PREFIX + "expected/RebaseExpected.lean": "b0fb0603c4dbc803f74b70a0e0f0a3ee349935b8",
    VERIFICATION_PREFIX + "expected/ContinuationCoverageExpected.lean": "9c0b4bcea422cc71638c4a4cfd77f0f3714b9b01",
    VERIFICATION_PREFIX + "expected/ContinuationPreSpreadExpected.lean": "2d842fe3a7d81e5ff0eeec0a71d0f0d1a47f7c35",
    VERIFICATION_PREFIX + "expected/ContinuationM26Expected.lean": "80b6a93c9ddf34052cf829f65ed713690bafab26",
    VERIFICATION_PREFIX + "expected/WeightedExpected.lean": "e734402c1d91a78a59154b7e8b0c5ef22ad2b414",
    VERIFICATION_PREFIX + "expected/ContinuationM24FillingExpected.lean": "091a905449536e4f42d6eb860e5b01884ba59dd1",
    VERIFICATION_PREFIX + "expected/ContinuationM25Expected.lean": "bfab1ce233972c71cf865d9bc7bb4f881c89eacb",
    VERIFICATION_PREFIX + "expected/SamplingJetExpected.lean": "7c5f990ee68987a788b8266213d4314cd01de9af",
    VERIFICATION_PREFIX + "expected/SamplingTailExpected.lean": "cb160a7af1e716d3c8db1fd09c3813d66746ee86",
    VERIFICATION_PREFIX + "expected/SlowOrderExpected.lean": "3a634d52b8d365db7c8c015c9e369da9e0fa2f18",
}
FROZEN_VERIFICATION = {
    VERIFICATION_PREFIX + name
    for name in (
        "SOURCE_LOCK.json", "ADDED_PATHS.json", "CONTRACTS.json", "CANDIDATES.json",
        "RESEARCH_EXTENSION_CONTRACTS.json",
    )
}
WORKFLOW_PATTERN = re.compile(r"\.github/workflows/step4-pr333-[a-z0-9-]+\.yml")


def _pin_line(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def _delta(before, after):
    require(before.keys() <= after.keys(), "Step 4 inventory removes or renames a tracked path")
    return {
        "added": {path: list(after[path]) for path in sorted(after.keys() - before.keys())},
        "edited": {path: list(after[path]) for path in sorted(before) if before[path] != after[path]},
    }


def _approved_namespace(path, blob, *, added):
    if path == POLICY or path in FROZEN_VERIFICATION:
        return False
    if path in (FRAMEWORK_ADDITIONS if added else FRAMEWORK_EDITS):
        return True
    if path.startswith(CANDIDATE_PREFIXES) and path.endswith(".lean"):
        return True
    if path.startswith(VERIFICATION_PREFIX):
        if added or not path.startswith(VERIFICATION_PREFIX + "expected/"):
            return True
        return REVIEWED_EXPECTED_REPAIRS.get(path) == blob
    return added and WORKFLOW_PATTERN.fullmatch(path) is not None


def _authored_delta(base, stack, authored, active):
    frozen_stack = _delta(base, stack)
    require(len(frozen_stack["added"]) == 267 and not frozen_stack["edited"],
            "Historical Step 4 stack must remain the exact additive baseline")
    require(active <= base.keys() and all(stack[path] == base[path] for path in active),
            "Historical Step 4 stack changed a canonical product")
    delta = _delta(stack, authored)
    require(SELF in delta["added"] and DISPATCHER in delta["edited"],
            "Step 4 successor validator and authenticated dispatcher are required")
    for kind, entries in delta.items():
        for path, row in entries.items():
            require(path not in active and _approved_namespace(path, row[2], added=kind == "added"),
                    "Step 4 authored path outside reviewed scope: " + path)
            require(tuple(row[:2]) == REGULAR, "Step 4 source type or mode differs: " + path)
            require(re.fullmatch(r"[0-9a-f]{40}", row[2]), "Step 4 source blob differs: " + path)
    return delta


def make_policy(base, stack, authored, active, authorized_paths, authored_commit, authored_tree):
    """Seal the exact approved Git path list and all corresponding blob identities."""
    delta = _authored_delta(base, stack, authored, active)
    require(isinstance(authorized_paths, dict) and set(authorized_paths) == {"added", "edited"},
            "Reviewed Step 4 paths must contain added and edited lists")
    for kind, entries in delta.items():
        paths = authorized_paths[kind]
        require(isinstance(paths, list) and all(isinstance(path, str) for path in paths),
                "Reviewed Step 4 path list has invalid type")
        require(len(paths) == len(set(paths)) and set(paths) == entries.keys(),
                "Reviewed Step 4 path list differs: " + kind)
    require(re.fullmatch(r"[0-9a-f]{40}", authored_commit)
            and re.fullmatch(r"[0-9a-f]{40}", authored_tree), "Invalid Step 4 authored Git identity")
    return {
        "schema": SCHEMA,
        "base": BASE,
        "base_tree": BASE_TREE,
        "stack": STACK,
        "stack_tree": STACK_TREE,
        "authored": authored_commit,
        "authored_tree": authored_tree,
        "stack_to_authored": delta,
        "main_to_authored": _delta(base, authored),
    }


def classify(base, stack, authored, current, active, protected, policy,
             *, authored_commit, authored_tree, template, validator, policy_digest):
    """Check authored source and the separately classified canonical-product continuation."""
    require(isinstance(policy, dict) and set(policy) == {
        "schema", "base", "base_tree", "stack", "stack_tree", "authored", "authored_tree",
        "stack_to_authored", "main_to_authored",
    }, "Step 4 source policy schema differs")
    review = _authored_delta(base, stack, authored, active)
    expected = make_policy(
        base, stack, authored, active, {kind: list(paths) for kind, paths in review.items()},
        authored_commit, authored_tree,
    )
    require(policy == expected, "Step 4 reviewed path/blob inventory differs")
    require(re.fullmatch(r"[0-9a-f]{64}", policy_digest) and policy_digest != UNSEALED,
            "Step 4 source policy digest is unsealed")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Step 4 sealed successor inventory differs")
    require(current[POLICY][:2] == REGULAR and current[SELF][:2] == REGULAR,
            "Step 4 seal type or mode differs")
    require(template.count(_pin_line(UNSEALED)) == 1
            and validator == template.replace(_pin_line(UNSEALED), _pin_line(policy_digest)),
            "Step 4 validator differs from its reviewed template")
    require(protected <= active, "Step 4 protected generated inventory differs")
    generated = set()
    for path in authored:
        if path == SELF or current[path] == authored[path]:
            continue
        require(path in active - protected and current[path][:2] == REGULAR,
                "Unsealed Step 4 source or protected generated change: " + path)
        generated.add(path)
    return sorted(generated)


def _baselines(repo):
    from ..documentation_2026_11_26.archive_scope import git, tree
    from . import merge_all_scope as integrated
    from . import round7_minimum_sufficient_scope_v8 as msm_v8

    for commit, expected_tree in ((BASE, BASE_TREE), (STACK, STACK_TREE)):
        actual_tree = git(repo, "rev-parse", commit + "^{tree}").decode("ascii").strip()
        require(actual_tree == expected_tree, "Step 4 baseline tree differs: " + commit)
    git(repo, "merge-base", "--is-ancestor", BASE, STACK)
    historical = msm_v8.inspect(repo, BASE)
    require(historical["checked_commit"] == BASE and historical["checked_tree"] == BASE_TREE,
            "Step 4 predecessor source report differs")
    legacy, active, _ = integrated.baseline(repo)
    require(len(active) == 77 and len(integrated.REGISTERED_SHARDS) == 16
            and integrated.REGISTERED_SHARDS <= active, "Step 4 canonical product inventory differs")
    return tree(repo, BASE), tree(repo, STACK), historical, legacy, active, integrated.REGISTERED_SHARDS


def inspect(repo, head):
    from ..documentation_2026_11_26.archive_scope import git, tree

    base, stack, historical, legacy, active, protected = _baselines(repo)
    git(repo, "merge-base", "--is-ancestor", STACK, head)
    current = tree(repo, head)
    require(POLICY in current and SELF in current and POLICY_SHA256 != UNSEALED,
            "Missing reviewed Step 4 successor seal")
    raw_policy = git(repo, "cat-file", "blob", current[POLICY][2])
    require(sha256(raw_policy).hexdigest() == POLICY_SHA256, "Step 4 successor policy bytes differ")
    policy = load_bytes(raw_policy)
    authored_commit = policy.get("authored") if isinstance(policy, dict) else None
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Invalid Step 4 authored commit")
    git(repo, "merge-base", "--is-ancestor", STACK, authored_commit)
    git(repo, "merge-base", "--is-ancestor", authored_commit, head)
    authored_tree = git(repo, "rev-parse", authored_commit + "^{tree}").decode("ascii").strip()
    authored = tree(repo, authored_commit)
    require(SELF in authored, "Missing reviewed Step 4 validator template")
    template = git(repo, "cat-file", "blob", authored[SELF][2])
    validator = git(repo, "cat-file", "blob", current[SELF][2])
    generated = classify(
        base, stack, authored, current, active, protected, policy, authored_commit=authored_commit,
        authored_tree=authored_tree, template=template, validator=validator, policy_digest=POLICY_SHA256,
    )
    source_delta = policy["main_to_authored"]
    added = set(historical["delta"]["added"]) | set(source_delta["added"]) | {POLICY}
    edited = (set(historical["delta"]["edited"]) | set(source_delta["edited"])) - added
    historical.update(
        checked_commit=head,
        checked_tree=git(repo, "rev-parse", head + "^{tree}").decode("ascii").strip(),
        path_policy=POLICY_SHA256,
        step4_source_epoch=SCHEMA,
        step4_predecessor=BASE,
        step4_stack=STACK,
        step4_source_authored=authored_commit,
        step4_source_authored_tree=authored_tree,
        step4_generated_continuation=generated,
        delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
               "generated": sorted(path for path in active if current[path] != legacy[path])},
        generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
        step4_proof_acceptance=False,
    )
    return historical


def seal(repo, authored_commit, reviewed_paths, output):
    """Write the two seal files outside the checkout for reviewed publication."""
    from ..documentation_2026_11_26.archive_scope import git, tree
    from .source_scope import unlinked

    require(re.fullmatch(r"[0-9a-f]{40}", authored_commit), "A full authored commit SHA is required")
    repo = unlinked(repo).resolve()
    output = unlinked(output).resolve()
    require(output != repo and repo not in output.parents, "Step 4 seal output must be outside the checkout")
    base, stack, _, _, active, _ = _baselines(repo)
    git(repo, "merge-base", "--is-ancestor", STACK, authored_commit)
    authored_tree = git(repo, "rev-parse", authored_commit + "^{tree}").decode("ascii").strip()
    authored = tree(repo, authored_commit)
    reviewed = load_bytes(unlinked(reviewed_paths).read_bytes())
    policy = make_policy(base, stack, authored, active, reviewed, authored_commit, authored_tree)
    require(POLICY not in authored, "A reviewed Step 4 seal is already part of the authored tree")
    template = git(repo, "cat-file", "blob", authored[SELF][2])
    require(template.count(_pin_line(UNSEALED)) == 1, "The authored Step 4 validator is not an unsealed template")
    policy_bytes = canonical_bytes(policy) + b"\n"
    digest = sha256(policy_bytes).hexdigest()
    output.mkdir(parents=True, exist_ok=False)
    (output / Path(POLICY).name).write_bytes(policy_bytes)
    (output / Path(SELF).name).write_bytes(template.replace(_pin_line(UNSEALED), _pin_line(digest)))
    print(digest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--authored", required=True, help="Exact independently reviewed authored commit")
    parser.add_argument("--reviewed-paths", type=Path, required=True, help="JSON with added and edited path lists")
    parser.add_argument("--out", type=Path, required=True, help="Absent directory outside the checkout")
    args = parser.parse_args()
    seal(args.repo, args.authored, args.reviewed_paths, args.out)


if __name__ == "__main__":
    main()

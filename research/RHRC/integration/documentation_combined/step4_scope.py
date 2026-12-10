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
POLICY_SHA256 = "0000000000000000000000000000000000000000000000000000000000000000"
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
# Exact reviewed additions from the nine 9 December research handbacks.
# These exceptions authorize only the pinned added blob, never nearby paths or edits.
REVIEWED_SUPPLEMENTAL_ADDITIONS = {
    '.github/workflows/s4-m48-generic-support.yml': 'f662afa65b4ced8f656814711c33bb0013425385',
    '.github/workflows/step4-s34-joint-budget-isolated.yml': 'ddba677e1109c563bee568a23eff8b7d4be7e8b7',
    '.github/workflows/step4-s34-joint-compatibility-isolated.yml': '5d1fee4e907e65634cf6bd029148726d2ddc92ea',
    'research/step4-s34plus-20261209/17-unit-disposition.json': '2bbe30411ce80cba442527a7b82f799ccbe4a6bd',
    'research/step4-s34plus-20261209/controls-v8.json': 'fc47966b882507a37493678cc02f479fca500c7a',
    'research/step4-s34plus-20261209/evidence/concurrent-pr-update.json': 'b99df97740d2846c5df3dbec2d795f60c93bf22f',
    'research/step4-s34plus-20261209/evidence/hosted-ci-observation.json': '5ff4c73d2008dc29b9d8636dcdd72c89fe96131c',
    'research/step4-s34plus-20261209/evidence/qualification/cache-bootstrap-retry.log': '4356f207759d92cc3be33dde2c9960bb8a03d67e',
    'research/step4-s34plus-20261209/evidence/qualification/cache-bootstrap.log': '0ba23ecd29970d0f7c4170ecb3614e41084a0a16',
    'research/step4-s34plus-20261209/evidence/qualification/cache-native-bootstrap.json': 'aa7ce0a0c4674b84f1d2ca8eeebb54ec67a9adc3',
    'research/step4-s34plus-20261209/evidence/qualification/cache-native-bootstrap.log': '018693a368f4f5c438f6bf98c9a89a0f58b03856',
    'research/step4-s34plus-20261209/evidence/qualification/cache-native-final.exit': 'fc902f4f956b349ac5763a01f37a53ee607614d5',
    'research/step4-s34plus-20261209/evidence/qualification/cache-native-final.log': 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',
    'research/step4-s34plus-20261209/evidence/qualification/cache-native-sequential.log': '851e0d79eab8d46a3e6aa1a244174beb1f81f3dc',
    'research/step4-s34plus-20261209/evidence/qualification/cache-scalar-retry.json': '1604b214c1d9081d815cf28479e9941bfa441501',
    'research/step4-s34plus-20261209/evidence/qualification/cache-scalar-retry.log': 'dccdc271f83c791a28049d7462d6c5adc98af3f9',
    'research/step4-s34plus-20261209/evidence/qualification/cache-scalar.json': 'b1ed420aa62889c341781b2bd1dc18c965c3baa0',
    'research/step4-s34plus-20261209/evidence/qualification/cache-scalar.log': 'a87d508b9de10c249dddafba203b29526c5374ad',
    'research/step4-s34plus-20261209/evidence/qualification/compiler-provision.json': 'b218a84226595cb7e4542629d17e63b41ddc9b77',
    'research/step4-s34plus-20261209/evidence/qualification/focused-compilation-blocker.json': '71edc0eb757742a4d988626545d119d78c0fdd32',
    'research/step4-s34plus-20261209/evidence/qualification/historical_M48_failure_excerpt.log': '211fed8ac7a9377355bf045ff33158f7be8f61ae',
    'research/step4-s34plus-20261209/evidence/qualification/runtime-minimal-inventory.json': '50a89316f83700c1595fcce73dbacb921ac7aa66',
    'research/step4-s34plus-20261209/evidence/qualification/runtime-readonly-reuse-summary.json': '46663d6c0b93ed6d4e903a473dbc4683716d3832',
    'research/step4-s34plus-20261209/evidence/qualification/runtime-readonly-reuse.json': '27a90316296178d5583a7f6229dc9ec0eb57628b',
    'research/step4-s34plus-20261209/evidence/qualification/runtime-smoke.log': '72c763982a7a542ed34c5ae973d9c2f81819822d',
    'research/step4-s34plus-20261209/evidence/qualification/RuntimeSmoke.lean': '992d5af34254695ce916bb8965e96a4fd547aeba',
    'research/step4-s34plus-20261209/evidence/qualification/scalar-prerequisite.json': '51baf170e5bfbc8b4581ce271550bb22b767f21b',
    'research/step4-s34plus-20261209/evidence/qualification/scalar-prerequisite.log': '5c53b5a659d82be676e266bf8ce668e66516c08b',
    'research/step4-s34plus-20261209/evidence/qualification/source_control_receipt.json': 'f5dd53cfee71cb4cb1b5199fc96b3071453104c3',
    'research/step4-s34plus-20261209/evidence/selected_index_source_controls.json': '706a9744586e798659a60fa7eabc49f3b72cbe0d',
    'research/step4-s34plus-20261209/evidence/selected_prefix_budget_controls.json': '7f35b9fa94a0a3e7addab975faafded06b9fa7b6',
    'research/step4-s34plus-20261209/evidence/source_control_receipt_reconstructed.json': '83a5085f585ddcd8b24297cdc1eb4b228596e2d7',
    'research/step4-s34plus-20261209/evidence/source_policy.normal.log': 'd1bf084740229ce47cd0c55986f1cc0f12813fec',
    'research/step4-s34plus-20261209/evidence/source_policy.optimized.log': 'd51568bdfa63c69a8ebbb5715430f1a93839345d',
    'research/step4-s34plus-20261209/evidence/source-review.json': '4d9101e6e9a4d77fac4a1cfb76252ec79877c3df',
    'research/step4-s34plus-20261209/evidence/test_assembly.normal.log': 'd6f313440a58ce220f9ded21a3dfadb3b4c1a468',
    'research/step4-s34plus-20261209/evidence/test_assembly.optimized.log': 'a02866442f1a3271140570af99e3953b576d26b1',
    'research/step4-s34plus-20261209/HANDOFF.md': '052ed9f221519e971193cce35fc317dce847c7a4',
    'research/step4-s34plus-20261209/math-research.md': '7974b5389c8b560464c1f340e268a0007ac5d0ac',
    'research/step4-s34plus-20261209/selected_index_controls.js': 'd7ffd86fe75bb2b755a13e69ab696580e11fefc7',
    'research/step4-s34plus-20261209/source-manifest.json': 'f8cc85d80ce90348ac5fe905cced74c2a9c9716f',
    'verification/s4-m48-generic/controls.mjs': '0d9d3de5b318706dc56736cadacb33e5bdd82815',
    'verification/s4-m48-generic/finite-controls-local.json': 'fc4775995dfca65cdf0b50f9af8a89b6691d0934',
    'verification/s4-m48-generic/GenericSupportChecks.lean': 'b5fdd74baa65cf48211417584111cea73dcc2f2b',
    'verification/s4-m48-generic/M48IdentityOnlyNegative.lean': '3ed8a843aa8cc9b8562719a87ed4f24d0b41c975',
    'verification/s4-m48-generic/M48InterfaceChecks.lean': '9ec3f794b06e0f23d84c3cec08c8703e07d8daec',
    'verification/s4-m48-generic/qualify.py': 'c72d05b3133cdd8e222f1911c63d3e5623523ce2',
    'verification/s4-m48-generic/QuotientAxioms.lean': 'ea818979744875d85b32a5dead3eda2f279289b7',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/finite-controls.log': 'fc4775995dfca65cdf0b50f9af8a89b6691d0934',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/generic-support-receipt.json': '1e9e53d945a8221717b833aa974b0d53473cc080',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/lean-prefix.log': '5974f7e67ca265b7e17fef2d8234a16f31b2cf44',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/lean-version.log': '6081cfbd1bdb79493f0c1f89530d0306670dede0',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/mathlib-cache.log': '5c41ab63c2d4e1e4eeb0b7f23e24c39ab39be54a',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/stock-build.log': '60991a05566d2ed1ebd058a7f492a1ec493dec7b',
    'verification/s4-m48-generic/receipts/45d4615d-stock-failed/stock-repair-1.log': 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',
    'verification/s4-m48-generic/receipts/checker-preflight/bwrap-probe.log': '2a9dab503fcff3584b4b5cb227f3edd01b3656fe',
    'verification/s4-m48-generic/receipts/checker-preflight/checker-environment.json': 'b1c1e3693dba5bc0944edab26f422f14a78a6f23',
    'verification/s4-m48-generic/receipts/checker-preflight/checker-runner.log': '03168817b1b7173094b74b126435594d2cc718d2',
    'verification/s4-m48-generic/receipts/checker-preflight/checker-tools.sha256': '12e866c8dda566f320e8607f3a15d7859357baaa',
    'verification/s4-m48-generic/receipts/checker-preflight/invocation-exit.txt': 'd00491fd7e5bb6fa28c517a0bb32b8b506539d4d',
    'verification/s4-m48-generic/receipts/checker-preflight/invocation.json': '007d121540568c61ca444995b0f3d0285972cd88',
    'verification/s4-m48-generic/receipts/checker-preflight/invocation.log': '2a9dab503fcff3584b4b5cb227f3edd01b3656fe',
    'verification/s4-m48-generic/receipts/checker-preflight/scope-summary.json': 'bbcfebefd3cc91dd9e9ba9749e0cf881f651448d',
    'verification/s4-m48-generic/receipts/checker-preflight/userns-probe.log': 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',
    'verification/s4-m48-generic/receipts/exploratory/stock-repair-1.log': 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',
    'verification/s4-m48-generic/receipts/exploratory/stock-repair-2-tail.log': '0ebca4c37f38ba2b146e9629cc3c3cb2c5a14d8f',
    'verification/s4-m48-generic/receipts/exploratory/stock-repair-3.log': 'fb2782543eec38e363d2c3beaa6b47a182719fc5',
    'verification/s4-m48-generic/receipts/exploratory/stock-repair-4-disk-interrupted.log': 'f7f2448cd3410b4b9b3bfecf53a9eab34d94c52f',
    'verification/s4-m48-generic/receipts/exploratory/stock-repair-5-bounded.log': '99fa09666f09c9e661429531d0e49be16a312b8b',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/generic-proof-repair-statements.json': 'b338d96edf3cfb24c9f765c6cf3e758377981c20',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/generic-proof-repair.patch': '6803d5b9db47beeadd552ec62505bbd004fa1b0f',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/quotient-axioms-timeout.json': 'd569c3c9a01047a35437630f55be7069d9d45032',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/quotient-axioms-timeout.log': 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/scope-summary.json': '6d44bb1c46ca18a0dee757f673ec7eb4439a73bb',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/stock-price-import-probe-timeout.log': '56c1f9dc7bd8bd9bb597078586001bb9bcace1fa',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/stock-price-narrow-import-probe-timeout.log': '6aab22823b629a0cdbfe62f8a145cada64012512',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/stock-repair-4-disk-interrupted.log': 'f7f2448cd3410b4b9b3bfecf53a9eab34d94c52f',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/stock-repair-5-bounded.json': '016cac555404180fa0b8afe886219a4ebedcc48d',
    'verification/s4-m48-generic/receipts/final-stock-diagnostic/stock-repair-5-bounded.log': '540d5b960cecba074a4188bc9bd7e67fa4de1573',
    'verification/s4-m48-generic/receipts/local-b0df0bfd-cache-killed/finite-controls.log': 'fc4775995dfca65cdf0b50f9af8a89b6691d0934',
    'verification/s4-m48-generic/receipts/local-b0df0bfd-cache-killed/generic-support-receipt.json': '8c7ec39d71f2830160ba78f8b38cb9796dd26e40',
    'verification/s4-m48-generic/receipts/local-b0df0bfd-cache-killed/lean-prefix.log': '5974f7e67ca265b7e17fef2d8234a16f31b2cf44',
    'verification/s4-m48-generic/receipts/local-b0df0bfd-cache-killed/lean-version.log': '6081cfbd1bdb79493f0c1f89530d0306670dede0',
    'verification/s4-m48-generic/receipts/local-b0df0bfd-cache-killed/mathlib-cache.log': 'b8554483b5e435d7cd2bbc8a4d75dd2601070e75',
    'verification/s4-m48-generic/receipts/served-fixture-integers.json': 'd8b3e252f12f0f72cc58270eeebe992d23fea0d5',
    'verification/s4-m48-generic/REVIEW.md': '0bbb28eab31c0ab5f548327480ab44c3a4a16b7d',
    'verification/s4-m48-generic/S4CompletionExactCheck.lean': '2053b865f63ce1fd34099798fd891fc4419e6100',
    'verification/s4-m48-generic/S4CompletionExpected.lean': '0e5ff5b081c88da4a847d9b606126f51260fc153',
    'verification/s4-s34plus-integration/expected/QuotientCompatibilityExpected.lean': 'bbb7dfec7762b4485168f14393fe5564a58dea03',
    'verification/s4-s34plus-integration/expected/S4GenericExpected.lean': 'dc319d4fe0e91716372d29e3f7cca962cfa06369',
    'verification/s4-s34plus-integration/generic_replay.py': '394a723a7c26fdaa1abf77fa82a86fb762a99075',
    'verification/s4-s34plus-integration/QuotientCompatibilityChecks.lean': '285d3f3c4be79f6a1c91046f1fada0f1550a9259',
    'verification/s4-s34plus-integration/README.md': '1f1982912a5c6faf1ffe2542c516da8b3e2fa487',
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
    if path in REVIEWED_SUPPLEMENTAL_ADDITIONS:
        return added and REVIEWED_SUPPLEMENTAL_ADDITIONS[path] == blob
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

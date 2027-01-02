"""Authenticate the exact source union of the direct and native proof stacks."""

import argparse
from contextvars import ContextVar
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re

from ...graph.views import reachability_view
from ...tools.lean_imports import import_modules
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require
from . import compact_window_scope as compact
from . import source_scope as combined


BASE = "b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2"
BASE_TREE = "75991d9af7dbf45da720825237cb7e6aec1bc9ac"
DIRECT = "4fffe50f0313ebbf6b2486f44f6647647b7dff95"
DIRECT_TREE = "5f5e22b6e224e9433f20d52db5ece4ef5f0759e3"
COMMON = "3aefdaa46a4a16c5fd9978b9cf65b251c38ca2c1"
COMMON_TREE = "388cc6faa6a37bafa10538679bed54e978f1716b"
SCHEMA = "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1"
POLICY_SCHEMA = "RHRC_INTEGRATED_PROOF_STACK_POLICY_V1"
POLICY = combined.PREFIX + "MERGE_ALL_SCOPE.json"
VALIDATOR = combined.PREFIX + "merge_all_scope.py"
TEST = combined.PREFIX + "test_merge_all_scope.py"
POLICY_SHA256 = "3def01cff8dff1ce12bcb7c8545de5d7990fe37704880233e2121a2a569b7800"

CLASSES = "research/RHRC/graph/FILE_CLASSES.json"
SEMANTICS = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"
MERGED_SOURCE_CONFLICTS = {combined.CLI, combined.WORKFLOW, CLASSES, SEMANTICS}
WORKFLOW_EDITS = {
    ".github/workflows/compact-window-review.yml",
    ".github/workflows/direct-arithmetic-window-review.yml",
    ".github/workflows/direct-displacement-review.yml",
    ".github/workflows/master-paper-generalizations.yml",
}
ADDED = {POLICY, VALIDATOR, TEST}
EDITED = MERGED_SOURCE_CONFLICTS | WORKFLOW_EDITS
# Explicit successor of the authenticated integrated source, not a rewrite
# of its original parent union. The V1 source manifest stays immutable.
REPAIR_BASE = "39a1a01ede45249d5cb6815b70a46689e66924d9"
REPAIR_TREE = "e360dc4a578b164a54b0d624bc3baf90a1c2b906"
REPAIR_POLICY = combined.PREFIX + "MERGE_ALL_REPAIR_SCOPE.json"
REPAIR_POLICY_SCHEMA = "RHRC_INTEGRATED_PROOF_STACK_REPAIR_POLICY_V1"
REPAIR_POLICY_SHA256 = "8abb7e43ed7b8af9053c4244d731cc50e5507c1e38788c2006291bac8d3c2ff4"
REPAIR_EDITED = {
    ".github/workflows/direct-arithmetic-window-review.yml",
    ".github/workflows/documentation.yml",
    ".github/workflows/native-three-proof-frontier.yml",
    ".github/workflows/native-three-proof-review.yml",
    "research/RHRC/graph/FILE_CLASSES.json",
    "research/RHRC/integration/documentation_combined/merge_all_scope.py",
    "research/RHRC/integration/documentation_combined/test_merge_all_scope.py",
    "research/RHRC/integration/opica_composition/cli.py",
    "research/RHRC/integration/opica_composition/config.py",
    "research/RHRC/integration/opica_composition/qualification.py",
    "research/RHRC/integration/opica_composition/tests/test_cli.py",
    "research/RHRC/integration/opica_round4/math_gate.py",
    "verification/direct-arithmetic-window/controls.py",
    "verification/direct-arithmetic-window/routes.py",
    "verification/direct-arithmetic-window/stage.py",
    "verification/native-three-proof/ExpectedTypes.lean",
    "verification/native-three-proof/PoleDataControls.lean",
    "verification/native-three-proof/controls.py",
    "verification/native-three-proof/evidence.py",
    "verification/native-three-proof/frontier.py",
    "verification/native-three-proof/source_policy.py",
}
REGISTERED_SHARDS = {
    "research/RHRC/graph/compiler/registered_dependencies/"
    f"REGISTERED_DECLARATION_DEPENDENCIES-{key}.jsonl" for key in "0123456789abcdef"
}


def merge_parents(common, direct, native, active):
    require(common.keys() <= direct.keys() and common.keys() <= native.keys(),
            "An input branch deletes a shared historical path")
    require(REGISTERED_SHARDS <= active, "Historical registered dependency shard inventory differs")
    protected = REGISTERED_SHARDS | combined.historical.round6.FROZEN_PRODUCTS
    require(all(path in common and common[path] == direct[path] == native[path] for path in protected),
            "Input branches disagree on matched historical compiler products")
    result = {}
    conflicts = set()
    for path in direct.keys() | native.keys():
        ancestor = common.get(path)
        left, right = direct.get(path), native.get(path)
        if left == right or left == ancestor:
            result[path] = right
        elif right == ancestor:
            result[path] = left
        elif path in active:
            result[path] = right
        else:
            result[path] = right
            conflicts.add(path)
    require(conflicts == MERGED_SOURCE_CONFLICTS,
            "Unexpected or missing authored merge conflicts: " + repr(sorted(conflicts ^ MERGED_SOURCE_CONFLICTS)))
    return result


_baseline_cache = ContextVar("integrated_baseline_cache", default=None)


def baseline(repo):
    parents = ((COMMON, COMMON_TREE), (DIRECT, DIRECT_TREE), (BASE, BASE_TREE))
    for commit, expected_tree in parents:
        require(combined.value(repo, "rev-parse", commit + "^{tree}") == expected_tree,
                "An authenticated input proof tree differs: " + commit)
    require(combined.value(repo, "merge-base", DIRECT, BASE) == COMMON,
            "Pinned proof stacks do not share the reviewed fork")
    cache = _baseline_cache.get()
    if cache is None:
        return _build_baseline(repo)
    # Reauthenticate the one disk input even on hits. Only the immutable
    # archive and pinned parent union are shared across Round 7 validators.
    policy = combined.read_policy()
    key = (Path(repo).resolve(), parents, POLICY_SHA256, compact.BASE, compact.BASE_TREE,
           compact.strict_scope.POLICY_SHA256, sha256(json.dumps(policy, sort_keys=True).encode()).digest())
    if key not in cache:
        cache[key] = _build_baseline(repo)
    merged, active, archive = cache[key]
    return merged.copy(), active.copy(), deepcopy(archive)


def _build_baseline(repo):
    _strict_tree, active, archive = compact.baseline(repo)
    return merge_parents(tree(repo, COMMON), tree(repo, DIRECT), tree(repo, BASE), active), active, archive


def check_lock(policy):
    require(isinstance(policy, dict) and set(policy) == {"schema", "blobs", "validator_template_sha256"}
            and policy["schema"] == POLICY_SCHEMA and isinstance(policy["blobs"], dict)
            and set(policy["blobs"]) == EDITED | {TEST}, "Incorrect integrated authored path seal")
    require(isinstance(policy["validator_template_sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", policy["validator_template_sha256"])
            and all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value)
                    for value in policy["blobs"].values()), "Invalid integrated policy digests")


def classify(expected, current, active, policy):
    check_lock(policy)
    require(ADDED.isdisjoint(expected) and EDITED <= expected.keys()
            and active.isdisjoint(ADDED | EDITED), "Authored and generated inventories overlap")
    require(current.keys() == expected.keys() | ADDED, "Missing, extra, deleted or renamed integrated source")
    mutable = active - REGISTERED_SHARDS
    changed = {path for path in expected if current[path] != expected[path]}
    require(changed - mutable == EDITED,
            "Unexpected authored or protected source change: " + repr(sorted((changed - mutable) ^ EDITED)))
    require(all(current[path][:2] == combined.REGULAR for path in changed | ADDED),
            "Integrated source type or mode differs")
    for path, blob in policy["blobs"].items():
        require(current[path] == (*combined.REGULAR, blob), "Unsealed authored source: " + path)
    return {"added": sorted(ADDED), "edited": sorted(EDITED), "deleted": [],
            "generated": sorted(changed & mutable)}


def generated_delta(base, current, active):
    return compact.generated_delta(base, current, active - REGISTERED_SHARDS)


def classify_repair(original, current, active, policy):
    require(set(policy) == {"schema", "base", "tree", "blobs", "validator_template_sha256"}
            and policy["schema"] == REPAIR_POLICY_SCHEMA
            and policy["base"] == REPAIR_BASE and policy["tree"] == REPAIR_TREE
            and set(policy["blobs"]) == REPAIR_EDITED - {VALIDATOR}
            and re.fullmatch(r"[0-9a-f]{64}", policy["validator_template_sha256"]),
            "Incorrect repair policy seal")
    require(REPAIR_EDITED <= original.keys() and REPAIR_POLICY not in original
            and active.isdisjoint(REPAIR_EDITED | {REPAIR_POLICY})
            and current.keys() == original.keys() | {REPAIR_POLICY},
            "Repair source inventory differs")
    require(all(not p.endswith(".lean") or p in {
        "verification/native-three-proof/ExpectedTypes.lean",
        "verification/native-three-proof/PoleDataControls.lean"} for p in REPAIR_EDITED),
        "Production Lean source is outside the repair scope")
    changed = {p for p in original if original[p] != current[p]}
    mutable = active - REGISTERED_SHARDS
    require(changed - mutable == REPAIR_EDITED,
            "Unexpected authored or protected repair change: " + repr(sorted((changed-mutable)^REPAIR_EDITED)))
    require(all(current[p][:2] == combined.REGULAR for p in changed | {REPAIR_POLICY}),
            "Repair source type or mode differs")
    for p, blob in policy["blobs"].items():
        require(re.fullmatch(r"[0-9a-f]{40}", blob) and current[p] == (*combined.REGULAR, blob),
                "Unsealed repair source: " + p)
    return {"added": sorted({REPAIR_POLICY}), "edited": sorted(REPAIR_EDITED),
            "deleted": [], "generated": sorted(changed & mutable)}


def _inspect_integrated_tree(repo, head):
    """Historical V1/V1 repair inspection on an explicit immutable tree."""
    for parent in (DIRECT, BASE):
        git(repo, "merge-base", "--is-ancestor", parent, head)
    expected, active, archive = baseline(repo)
    current = tree(repo, head)
    git(repo, "merge-base", "--is-ancestor", REPAIR_BASE, head)
    require(combined.value(repo, "rev-parse", REPAIR_BASE + "^{tree}") == REPAIR_TREE,
            "Reviewed repair baseline differs")
    original = tree(repo, REPAIR_BASE)
    raw = git(repo, "cat-file", "blob", original[POLICY][2])
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Historical integrated source policy digest differs")
    policy = load_bytes(raw)
    historical = classify(expected, original, active, policy)
    old_validator = git(repo, "cat-file", "blob", original[VALIDATOR][2])
    require(combined.historical.round6.validator_template_hash(old_validator, POLICY_SHA256)
            == policy["validator_template_sha256"], "Historical integrated validator template differs")
    require(REPAIR_POLICY in current and VALIDATOR in current, "Repair source producer or seal is absent")
    raw_repair = git(repo, "cat-file", "blob", current[REPAIR_POLICY][2])
    require(sha256(raw_repair).hexdigest() == REPAIR_POLICY_SHA256, "Repair source policy digest differs")
    repair_policy = load_bytes(raw_repair)
    repaired = classify_repair(original, current, active, repair_policy)
    validator = git(repo, "cat-file", "blob", current[VALIDATOR][2])
    pin = ('REPAIR_POLICY_SHA256 = "' + REPAIR_POLICY_SHA256 + '"\n').encode("ascii")
    require(validator.count(pin) == 1, "Repair validator policy pin differs")
    template = validator.replace(pin, b'REPAIR_POLICY_SHA256 = "<repair-policy-sha256>"\n')
    require(sha256(template).hexdigest() == repair_policy["validator_template_sha256"],
            "Repair validator template differs")
    delta = {"added": sorted(set(historical["added"]) | set(repaired["added"])),
             "edited": sorted((set(historical["edited"]) | set(repaired["edited"])) -
                              set(historical["added"])),
             "deleted": [], "generated": sorted(p for p in active if current[p] != expected[p])}
    return {
        "schema": SCHEMA, "status": "PASS_SOURCE_SCOPE_ONLY",
        "checked_commit": head, "checked_tree": combined.value(repo, "rev-parse", head + "^{tree}"),
        "base": BASE, "base_tree": BASE_TREE, "direct_parent": DIRECT, "direct_tree": DIRECT_TREE,
        "path_policy": REPAIR_POLICY_SHA256, "delta": delta, "paper_archive": archive,
        "manifest_sha256": sha256(git(repo, "cat-file", "blob", current[combined.MANIFEST][2])).hexdigest(),
        "canonical_product_count": len(active), "unchanged_historical_product_count": 4,
        "preserved_matching_registered_shards": len(REGISTERED_SHARDS),
        "generated_freshness": "SEPARATE_CANONICAL_CHECK_REQUIRED",
        "current_compiler_accepted": False, "full_round4_accepted": False,
        "proof_acceptance": False, "independent_approval": False, "canonical_admission": False,
        "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
    }


def inspect_committed_tree(repo=combined.REPO):
    # Never cache worktree, child, ancestry or classification decisions.
    token = _baseline_cache.set({})
    try:
        return _inspect_committed_tree(repo)
    finally:
        _baseline_cache.reset(token)


def _inspect_committed_tree(repo):
    repo = combined.unlinked(repo).resolve()
    head = combined.value(repo, "rev-parse", "HEAD")
    # Dispatch by authenticated ancestry, not a mutable policy marker. A
    # descendant cannot regain the historical scope by removing its new seal.
    import subprocess
    from . import maintenance_scope
    # Both immutable ancestries require a separately sealed composition.
    # Neither a removable marker nor either single-parent policy can admit it.
    def composition_ancestor(anchor):
        found = subprocess.run(
            ["git", "--no-replace-objects", "-C", str(repo), "cat-file", "-e", anchor + "^{commit}"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        if found.returncode != 0:
            return False
        ancestor = subprocess.run(
            ["git", "--no-replace-objects", "-C", str(repo), "merge-base", "--is-ancestor", anchor, head],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        require(ancestor.returncode in (0, 1), "Cannot authenticate composed ancestry")
        return ancestor.returncode == 0

    maintenance_base = "f2df1d937f1da73bd216174cf21344da90aeea81"
    if head != maintenance_base and composition_ancestor(maintenance_base):
        from . import ci_maintenance_scope
        return ci_maintenance_scope.inspect(repo, head)
    require(combined.PREFIX + "ci_maintenance_scope.py" not in tree(repo, head),
            "Unreviewed CI maintenance marker")

    native_tensor_base = "c60de92bdcee566dcf9436fc26fecb2dc8ed09ad"
    if head != native_tensor_base and composition_ancestor(native_tensor_base):
        from . import native_tensor_scope
        return native_tensor_scope.inspect(repo, head)
    require(combined.PREFIX + "native_tensor_scope.py" not in tree(repo, head),
            "Unreviewed native tensor verification marker")

    proof_guide_base = "978c13eba5d90393bda7071be921db06e11614d3"
    if head != proof_guide_base and composition_ancestor(proof_guide_base):
        from . import proof_guide_scope
        return proof_guide_scope.inspect(repo, head)
    require(combined.PREFIX + "proof_guide_scope.py" not in tree(repo, head),
            "Unreviewed proof guide source marker")

    s5_base = "b22fb725c4956d3a2bf23e2f3bd744fbfbc0ff0f"
    if head != s5_base and composition_ancestor(s5_base):
        from . import s5_transfer_scope
        return s5_transfer_scope.inspect(repo, head)
    require(combined.PREFIX + "s5_transfer_scope.py" not in tree(repo, head),
            "Unreviewed S5 transfer source marker")

    receipt_base = "89af0fdf0049086224ba67548c8889fc1aa911bb"
    if head != receipt_base and composition_ancestor(receipt_base):
        from . import step4_opica_receipt_scope
        return step4_opica_receipt_scope.inspect(repo, head)
    require(combined.PREFIX + "step4_opica_receipt_scope.py" not in tree(repo, head),
            "Unreviewed Round 4 archive reader marker")

    ci_repair_base = "c69804f399839dec6ea972bca4a7b0cab49d9092"
    if head != ci_repair_base and composition_ancestor(ci_repair_base):
        from . import step4_ci_repair_scope
        return step4_ci_repair_scope.inspect(repo, head)
    require(combined.PREFIX + "step4_ci_repair_scope.py" not in tree(repo, head),
            "Unreviewed native CI repair source marker")

    native_continuation_base = "96555f1f47974e1844dbc74b44d289c1f386f297"
    if head != native_continuation_base and composition_ancestor(native_continuation_base):
        from . import step4_native_continuation_scope
        return step4_native_continuation_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_NATIVE_CONTINUATION_SCOPE.json" not in tree(repo, head),
            "Unreviewed native continuation source marker")

    native_round8_base = "ea9772aebc3abed9c655dfa9068ad52c26a3e3ee"
    if head != native_round8_base and composition_ancestor(native_round8_base):
        from . import step4_native_round8_scope
        return step4_native_round8_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_NATIVE_ROUND8_SCOPE.json" not in tree(repo, head),
            "Unreviewed native Round8 source marker")

    composed_v2_repair = "3dc1cc3f0bceb11f34ac222ca4088a6de350395b"
    composed_v2_research = "da429f767bc4bad8d815f7aed2b85982ad15f237"
    if composition_ancestor(composed_v2_repair) and composition_ancestor(composed_v2_research):
        from . import step4_research_composition_scope_v2
        return step4_research_composition_scope_v2.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json" not in tree(repo, head),
            "Unreviewed research composition V2 marker")

    composed_research = "22f55b2e145b5b2c665d023a842163ef700ed67e"
    composed_repair = "600018f35a5da7b1c6d51570ea089be75bc88ec0"
    if composition_ancestor(composed_research) and composition_ancestor(composed_repair):
        from . import step4_research_composition_scope
        return step4_research_composition_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_SCOPE.json" not in tree(repo, head),
            "Unreviewed research composition marker")

    repair_v2_base = "600018f35a5da7b1c6d51570ea089be75bc88ec0"
    if head != repair_v2_base and composition_ancestor(repair_v2_base):
        from . import step4_repair_scope_v2
        return step4_repair_scope_v2.inspect(repo, head)
    require(combined.PREFIX + "STEP4_REPAIR_V2_SCOPE.json" not in tree(repo, head),
            "Unreviewed qualification repair V2 marker")

    repair_base = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
    if head != repair_base and composition_ancestor(repair_base):
        from . import step4_repair_scope
        return step4_repair_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_REPAIR_SCOPE.json" not in tree(repo, head),
            "Unreviewed qualification repair marker")

    r3_anchor = "fcb5e2c969438028371679b9f441eeba872383f3"
    r3_policy = combined.PREFIX + "STEP4_R3_SUCCESSOR_SCOPE.json"
    if composition_ancestor(r3_anchor):
        from . import step4_r3_scope
        return step4_r3_scope.inspect(repo, head)
    require(r3_policy not in tree(repo, head), "Unreviewed Round 3 successor marker")

    composed_policy = combined.PREFIX + "STEP4_PUBLICATION_SCOPE.json"
    if (composition_ancestor("c96129d922b43a20e2a7bc4d795bb03dc84347e3")
            and composition_ancestor("1da0bcb38aad454cb84682053bccc2118dcfe065")):
        require(composed_policy in tree(repo, head), "Missing Step 4/publication composition seal")
        from . import step4_publication_scope
        return step4_publication_scope.inspect(repo, head)
    require(composed_policy not in tree(repo, head), "Unreviewed composition marker")
    step4_anchor = "c96129d922b43a20e2a7bc4d795bb03dc84347e3"
    step4_policy = combined.PREFIX + "STEP4_SUCCESSOR_SCOPE.json"
    present = subprocess.run(
        ["git", "--no-replace-objects", "-C", str(repo), "cat-file", "-e", step4_anchor + "^{commit}"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    if present.returncode == 0:
        ancestry = subprocess.run(
            ["git", "--no-replace-objects", "-C", str(repo), "merge-base", "--is-ancestor", step4_anchor, head]
        )
        require(ancestry.returncode in (0, 1), "Cannot authenticate Step 4 ancestry")
        if ancestry.returncode == 0:
            require(step4_policy in tree(repo, head), "Missing reviewed Step 4 successor seal")
            from . import step4_scope
            return step4_scope.inspect(repo, head)
    require(step4_policy not in tree(repo, head), "Unreviewed Step 4 successor marker")
    from . import december_publication_scope as december
    publication_available = subprocess.run(
        ["git", "--no-replace-objects", "-C", str(repo), "cat-file", "-e", december.PUBLICATION + "^{commit}"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    if publication_available.returncode == 0:
        publication_ancestry = subprocess.run(
            ["git", "--no-replace-objects", "-C", str(repo), "merge-base", "--is-ancestor", december.PUBLICATION, head],
        )
        require(publication_ancestry.returncode in (0, 1), "Cannot authenticate December publication ancestry")
        if publication_ancestry.returncode == 0:
            return december.inspect(repo, head)
    require(december.POLICY not in tree(repo, head), "Unreviewed December documentation policy")
    # V8 is sealed by immutable first-authored ancestry.
    msm_v8_anchor = "f8bd19f0f70b990b2745b56523b2483112ed8c46"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v8_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v8 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v8_anchor,head])
        require(msm_v8.returncode in (0,1),"Cannot authenticate MSM V8 ancestry")
        if msm_v8.returncode == 0:
            from . import round7_minimum_sufficient_scope_v8
            return round7_minimum_sufficient_scope_v8.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V8_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V8 marker")
    # V7 is sealed by immutable first-authored ancestry, never by a removable marker.
    msm_v7_anchor = "71efe4c0e4c35ac8b72c6052fab17202643ffe46"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v7_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v7 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v7_anchor,head])
        require(msm_v7.returncode in (0,1),"Cannot authenticate MSM V7 ancestry")
        if msm_v7.returncode == 0:
            from . import round7_minimum_sufficient_scope_v7
            return round7_minimum_sufficient_scope_v7.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V7_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V7 marker")
    # The V6 repair checkpoint is identified by authenticated ancestry.
    msm_v6_anchor = "60e48d13a222d10e1ea83525d7502e64b44252ea"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v6_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v6 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v6_anchor,head])
        require(msm_v6.returncode in (0,1),"Cannot authenticate MSM V6 ancestry")
        if msm_v6.returncode == 0:
            from . import round7_minimum_sufficient_scope_v6
            return round7_minimum_sufficient_scope_v6.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V6_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V6 marker")
    # The V5 repair checkpoint is identified by authenticated ancestry.
    msm_v5_anchor = "362e4999f996e750ef80e90c8f69b4ddc6ac2c72"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v5_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v5 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v5_anchor,head])
        require(msm_v5.returncode in (0,1),"Cannot authenticate MSM V5 ancestry")
        if msm_v5.returncode == 0:
            from . import round7_minimum_sufficient_scope_v5
            return round7_minimum_sufficient_scope_v5.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V5_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V5 marker")
    # The V4 repair checkpoint is identified by authenticated ancestry.
    msm_v4_anchor = "b7abdc9aef999bfa2b57616533fc34e9dff4fc1e"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v4_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v4 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v4_anchor,head])
        require(msm_v4.returncode in (0,1),"Cannot authenticate MSM V4 ancestry")
        if msm_v4.returncode == 0:
            from . import round7_minimum_sufficient_scope_v4
            return round7_minimum_sufficient_scope_v4.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V4_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V4 marker")
    # The V3 repair checkpoint is identified by authenticated ancestry.
    msm_v3_anchor = "b5f8c3059c8191b0933a88229212a655d4dcd7e4"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v3_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v3 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v3_anchor,head])
        require(msm_v3.returncode in (0,1),"Cannot authenticate MSM V3 ancestry")
        if msm_v3.returncode == 0:
            from . import round7_minimum_sufficient_scope_v3
            return round7_minimum_sufficient_scope_v3.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V3_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V3 marker")
    # V2 repair is identified by its immutable first commit, not a removable marker.
    msm_v2_anchor = "5c01f500a620b416436be860cea1b20e6b74e56b"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_v2_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm_v2 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_v2_anchor,head])
        require(msm_v2.returncode in (0,1),"Cannot authenticate MSM V2 ancestry")
        if msm_v2.returncode == 0:
            from . import round7_minimum_sufficient_scope_v2
            return round7_minimum_sufficient_scope_v2.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V2_SCOPE.json" not in tree(repo,head),"Unreviewed MSM V2 marker")
    # MSM is an additive audited successor; it cannot downgrade to V10.
    msm_anchor = "2458350c07f7d8fc6c15dddc7e4a129b2171f446"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",msm_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        msm = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",msm_anchor,head])
        require(msm.returncode in (0,1),"Cannot authenticate MSM successor ancestry")
        if msm.returncode == 0:
            from . import round7_minimum_sufficient_scope_v1
            return round7_minimum_sufficient_scope_v1.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_MINIMUM_SUFFICIENT_V1_SCOPE.json" not in tree(repo,head),"Unreviewed MSM marker")
    # V10 is the final planned completion successor, dispatched by ancestry.
    v10_anchor = "1b38ce1fdfa62ab6d5a13e27321daf303cbfbdf9"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",v10_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        v10 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",v10_anchor,head])
        require(v10.returncode in (0,1),"Cannot authenticate R10 completion ancestry")
        if v10.returncode == 0:
            from . import round7_scope_v10
            return round7_scope_v10.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_COMPLETION_V10_SCOPE.json" not in tree(repo,head),"Unreviewed R10 completion marker")
    # V9 is an immutable descendant of V8, never a marker-only downgrade.
    v9_anchor = "6d448e0c1f0b0051e480402ca7a06d3310a3cb0b"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",v9_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        v9 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",v9_anchor,head])
        require(v9.returncode in (0,1),"Cannot authenticate R9 repair ancestry")
        if v9.returncode == 0:
            from . import round7_scope_v9
            return round7_scope_v9.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_REPAIR_V9_SCOPE.json" not in tree(repo,head),"Unreviewed R9 repair marker")
    # V8 authenticates the exact execution successor, preserving all prior seals.
    execution_anchor = "9d6c87465b80d9e893c055e6c3299390ad010dc6"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",execution_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        execution = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",execution_anchor,head])
        require(execution.returncode in (0,1),"Cannot authenticate R8 execution ancestry")
        if execution.returncode == 0:
            from . import round7_scope_v8
            return round7_scope_v8.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_EXECUTION_SCOPE.json" not in tree(repo,head),"Unreviewed R8 execution marker")
    # V7 authenticates the exact reliability repair and all preceding seals.
    reliability_anchor = "f53aa1358af26d9ea2ab9ae8e66b5bcd9ff03a2d"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",reliability_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        reliability = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",reliability_anchor,head])
        require(reliability.returncode in (0,1),"Cannot authenticate R7 reliability ancestry")
        if reliability.returncode == 0:
            from . import round7_scope_v7
            return round7_scope_v7.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_RELIABILITY_SCOPE.json" not in tree(repo,head),"Unreviewed R7 reliability marker")
    # V6 retains every earlier source seal and authenticates retrieval repair.
    retrieval_anchor = "88651576495a51083607fe24983b66c4f1837f17"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",retrieval_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        retrieval = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",retrieval_anchor,head])
        require(retrieval.returncode in (0,1),"Cannot authenticate R7 retrieval ancestry")
        if retrieval.returncode == 0:
            from . import round7_scope_v6
            return round7_scope_v6.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_RETRIEVAL_SCOPE.json" not in tree(repo,head),"Unreviewed R7 retrieval marker")
    # V5 authenticates the exact historical-CI hardening successor.
    hardened_anchor = "ddace679ab981045cb27db4e214b8a91f065269c"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",hardened_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        hardened = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",hardened_anchor,head])
        require(hardened.returncode in (0,1),"Cannot authenticate R7 hardened ancestry")
        if hardened.returncode == 0:
            from . import round7_scope_v5
            return round7_scope_v5.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_HARDENED_SCOPE.json" not in tree(repo,head),"Unreviewed R7 hardened marker")
    # V4 seals the overnight implementation, never a mutable marker downgrade.
    overnight_anchor = "9413920836ae071ec0de45faa70afda960567391"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",overnight_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        overnight = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",overnight_anchor,head])
        require(overnight.returncode in (0,1),"Cannot authenticate R7 overnight ancestry")
        if overnight.returncode == 0:
            from . import round7_scope_v4
            return round7_scope_v4.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_OVERNIGHT_SCOPE.json" not in tree(repo,head),"Unreviewed R7 overnight marker")
    # V3 preserves the V2 launch seal and authenticates its exact repair delta.
    repair_anchor = "e49f665ad3f040a8d087346257fb18424fcf39f9"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",repair_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        repair = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",repair_anchor,head])
        require(repair.returncode in (0,1),"Cannot authenticate R7 repair ancestry")
        if repair.returncode == 0:
            from . import round7_scope_v3
            return round7_scope_v3.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_REPAIR_SCOPE.json" not in tree(repo,head),"Unreviewed R7 repair marker")
    # V2 is a separately sealed additive successor, not a rewrite of V1.
    launch_anchor = "b86cdf23d259db8977eef0c364eac3d1a92c24ca"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",launch_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        launch = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",launch_anchor,head])
        require(launch.returncode in (0,1),"Cannot authenticate R7 launch ancestry")
        if launch.returncode == 0:
            from . import round7_scope_v2
            return round7_scope_v2.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_LAUNCH_SCOPE.json" not in tree(repo,head),"Unreviewed R7 launch marker")
    # The first authored R7 commit is an immutable ancestry boundary. A
    # descendant cannot drop the new policy and fall back to maintenance V1.
    r7_anchor = "683918d8c41408128371e9af492c5d7de6323005"
    present = subprocess.run(["git","--no-replace-objects","-C",str(repo),"cat-file","-e",r7_anchor+"^{commit}"],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if present.returncode == 0:
        r7 = subprocess.run(["git","--no-replace-objects","-C",str(repo),"merge-base","--is-ancestor",r7_anchor,head])
        require(r7.returncode in (0,1),"Cannot authenticate R7 ancestry")
        if r7.returncode == 0:
            from . import round7_scope
            return round7_scope.inspect(repo,head)
    require(combined.PREFIX+"ROUND7_SOURCE_SCOPE.json" not in tree(repo,head),"Unreviewed R7 marker")
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo),
                             "merge-base", "--is-ancestor", maintenance_scope.BASE, head],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode in (0, 1), "Cannot authenticate maintenance ancestry")
    if result.returncode == 0:
        return maintenance_scope.inspect(repo, head)
    require(maintenance_scope.POLICY not in tree(repo, head),
            "Unreviewed maintenance marker on historical source")
    return _inspect_integrated_tree(repo, head)


def validate_descendant(repo=combined.REPO, *, require_clean=False):
    repo = combined.unlinked(repo).resolve()
    report = inspect_committed_tree(repo)
    current = tree(repo, report["checked_commit"])
    combined.historical.check_worktree(repo, current)
    combined.validate_workflow_migration(repo)
    prefixes = ("Zeta23/", "Zeta23Arithmetic/", "Zeta23WindowArithmetic/", "verification/",
                "research/", ".github/", "docs/examples/")
    sources = (".lean", ".lean.in", ".py", ".sh", ".yml", ".yaml")
    for name in git(repo, "ls-files", "-z", "--others", "--ignored", "--exclude-standard").split(b"\0"):
        path = name.decode()
        require(not (path.startswith(prefixes) and path.endswith(sources)),
                "Ignored proof or executable source: " + path)
    require(report["checked_commit"] == combined.value(repo, "rev-parse", "HEAD"),
            "Checkout moved during integrated source inspection")
    if require_clean:
        require(not git(repo, "status", "--porcelain", "--untracked-files=all"),
                "Dirty integrated source checkout")
    return report


def check_classification(repo=combined.REPO):
    repo = Path(repo)
    source = validate_descendant(repo, require_clean=True)
    classes = load_bytes((repo / CLASSES).read_bytes())
    semantics = load_bytes((repo / SEMANTICS).read_bytes())
    rules = [(re.compile(row["pattern"]), row["file_class"]) for row in classes["rules"]]
    modules = {}
    for path in tree(repo, source["checked_commit"]):
        kind = next((kind for pattern, kind in rules if pattern.search(path)), None)
        require(kind is not None and kind != classes["unknown_class"], "Unclassified tracked path: " + path)
        if kind in ("LEAN_ROOT", "LEAN_SOURCE"):
            require(path == "Zeta23.lean" or path.startswith(
                    ("Zeta23/", "Zeta23Arithmetic/", "Zeta23WindowArithmetic/", "comparator/")),
                    "Unexpected Lean source root: " + path)
            module = path.removeprefix("comparator/").removesuffix(".lean").replace("/", ".")
            require(module not in modules, "Duplicate local Lean module: " + module)
            modules[module] = path
    imports = {module: import_modules((repo / path).read_text(encoding="utf-8"))
               for module, path in modules.items()}
    comparators = [module for module, path in modules.items()
                   if path.startswith("comparator/") and path.count("/") == 1]
    standalone = set(reachability_view(imports, comparators)["standalone_or_auxiliary"])
    require(standalone == semantics["standalone_module_roles"].keys(),
            "Exact standalone module census differs: " +
            repr(sorted(standalone ^ semantics["standalone_module_roles"].keys())))
    require(set(semantics["reachable_module_roles"]) <= modules.keys() - standalone,
            "A configured reachable Lean module is not reachable")
    return {"schema": SCHEMA, "classification": "PASS", "tracked_paths": len(tree(repo, "HEAD")),
            "terminal_claim": "RH_OPEN"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--check-classification", action="store_true")
    args = parser.parse_args()
    report = check_classification() if args.check_classification else validate_descendant(require_clean=True)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

"""Authenticate the ordered native proof, both verification profiles and their publication."""

from hashlib import sha256

from . import merge_all_scope as integrated
from . import proof_guide_scope as prior
from . import step4_ci_repair_scope as ci
from .step4_native_continuation_scope import (
    DISPATCHER, GRAPH, PREFIX, REGULAR, blob, git, require, row, value,
)
from ..documentation_2026_11_26.archive_scope import tree
from ..opica_composition.descendant import (
    exact_rule, preserve_agent_instructions, preserve_documentation_renderer,
    validate_classification_extension,
)
from ..opica_composition.canonical import load_bytes

SCHEMA = "RHRC_NATIVE_TENSOR_VERIFICATION_SOURCE_V1"
BASE = "c60de92bdcee566dcf9436fc26fecb2dc8ed09ad"
BASE_TREE = "b85e60d623a9e3172e33091a1738de678e2677da"
PREVIOUS_POLICY = "069e4d38dbc9537b6641137c358cf87e8ad4357e4294ecba4ebd2dea94944a97"
AUTHORED = "d1b057afa4d29432656e5549d88c429d2d205b60"
SELF = PREFIX + "native_tensor_scope.py"
ARCHIVE = "verification/rh-six/archive/51996539046/"
NATIVE = "verification/native-tensor-step4/archive/"
# From the clean S5 build through the final Lean and Nanoda comparison.
PROOF_HISTORY = (
    "f4b50feade4d6d2415eb3f64bdb1b5c0aaeac3f6",
    "ca78729e46fa7f714a295745173511794762d945",
    "8b1617caa8fd2ae132554bdc86ca9f37db785c25",
    "6ae569d77d64a856cc566f701532713685737a36",
    "444cebab696619bf902ac727c4903afefce5afeb",
    "9d3b6b82b3ca8121306541569fb0cc1e2cebad78",
    "2a25171452c064798e05125f9ade28bcef574baf",
)
PROOF = PROOF_HISTORY[-1]
PROOF_TREE = "afde51c5c24eef8517cf998dc4382612a2482712"
PINS = {
    DISPATCHER: "2ec57192a51e5624ff9faa5e6543ed4d9ec0bc72aa1215664b500dfb3e6bc026",
    ARCHIVE + "summary.zip": "93c9827d9a48d13a1f386b430279144b96ed80263093ad411b9033a3c1007cb0",
    ARCHIVE + "index.json": "acf7472cddcbfee559b59c867f8f1092c7bfb2d9ea82a5c00516a53285fa8c3e",
    NATIVE + "52045763127/s5-clean.zip": "2b2c5f1c91de29c9af0665318b79e825413f15042c020d7fc56ac2d0abb8c4ee",
    NATIVE + "52055154725/ordered-verification.zip": "c01e89bfb8667eb37f03d7e30f605a9d41e141af1ffb400ad08ad7ebb50ac555",
    NATIVE + "index.json": "36cb77115b9f4ddfcfc68f1d28d74421e8bdb9fb05f8423129a96dc0e715416d",
}
CLASSES = {
    "CI_WORKFLOW": [
        ".github/workflows/native-tensor-receipts.yml",
        ".github/workflows/native-tensor-step4.yml",
        ".github/workflows/rh-six-main.yml",
    ],
    "BUILD_CONFIGURATION": [
        "verification/native-tensor-step4/archive/.gitattributes",
        "verification/rh-six/archive/.gitattributes",
    ],
    "DOCUMENTATION": [
        "research/NativeTensorStep4/README.md",
        "verification/native-tensor-step4/README.md",
        "verification/rh-six/README.md",
    ],
    "RESEARCH_RECEIPT": [
        "verification/native-tensor-step4/archive/52045763127/s5-clean.zip",
        "verification/native-tensor-step4/archive/52055154725/ordered-verification.zip",
        "verification/native-tensor-step4/archive/index.json",
        "verification/rh-six/archive/51996539046/index.json",
        "verification/rh-six/archive/51996539046/summary.zip",
    ],
    "RESEARCH_EXECUTABLE": [
        "research/NativeTensorStep4/build.py",
        "research/NativeTensorStep4/check.sh",
        "research/NativeTensorStep4/test_build.py",
        "research/NativeTensorStep4/verify.py",
        "research/RHRC/integration/documentation_combined/native_tensor_scope.py",
        "research/RHRC/integration/documentation_combined/test_native_tensor_scope.py",
        "verification/native-tensor-step4/test_archive.py",
        "verification/native-tensor-step4/verify_archive.py",
        "verification/rh-six/five/main.py",
        "verification/rh-six/nanoda/check.sh",
        "verification/rh-six/seal.py",
        "verification/rh-six/stage.sh",
        "verification/rh-six/summary.py",
        "verification/rh-six/tensor/run.sh",
        "verification/rh-six/tensor/verify.py",
        "verification/rh-six/test_archive.py",
        "verification/rh-six/test_summary.py",
        "verification/rh-six/verify_archive.py",
    ],
    "LICENSE_OR_METADATA": [
        "research/NativeTensorStep4/NOTICE",
    ],
    "RESEARCH_FIXTURE": [
        "research/NativeTensorStep4/NativeTensor/C1.lean",
        "research/NativeTensorStep4/NativeTensor/Compare.lean",
        "research/NativeTensorStep4/NativeTensor/Finish.lean",
        "research/NativeTensorStep4/NativeTensor/S5.lean",
        "research/NativeTensorStep4/NativeTensor/Witness.lean",
        "research/NativeTensorStep4/audit/Audit.lean",
        "research/NativeTensorStep4/audit/CheckC1.lean",
        "research/NativeTensorStep4/audit/CheckFinish.lean",
        "research/NativeTensorStep4/audit/CheckS5.lean",
        "research/NativeTensorStep4/c1-port.json",
        "research/NativeTensorStep4/c1-sources.json",
    ],
}
ADDED = frozenset(path for paths in CLASSES.values() for path in paths)
PROOF_FILES = frozenset(p for p in ADDED if p.startswith("research/NativeTensorStep4/")) | {
    ".github/workflows/native-tensor-step4.yml",
}
GUIDES = prior.GUIDES | {"PROOFS.md", "AGENTS.md", "docs/AGENT_GUIDE.md"}
EDITED = GUIDES | {DISPATCHER, GRAPH}


def graph_rules():
    return [exact_rule("native_tensor_20261227_" + role.lower(), paths, role, "AUDIT_ONLY")
            for role, paths in CLASSES.items()]


def check_authored(before, current, read):
    require(current.keys() == before.keys() | ADDED and ADDED.isdisjoint(before),
            "Unexpected native tensor inventory")
    require({p for p in before if before[p] != current[p]} == EDITED, "Unexpected native tensor edits")
    require(all(current[p][:2] == REGULAR for p in ADDED | EDITED), "Nonregular native tensor path")
    for path, digest in PINS.items():
        require(sha256(read(current, path)).hexdigest() == digest, "Changed native tensor pin: " + path)
    for path in sorted(GUIDES):
        preserve_documentation_renderer(read(current, path), read(before, path), path=path)
    preserve_agent_instructions(read(current, "AGENTS.md"), read(before, "AGENTS.md"))
    validate_classification_extension(load_bytes(read(current, GRAPH)), load_bytes(read(before, GRAPH)),
                                      graph_rules())


def lineage(head, authored, records, snapshot, read, active):
    """Review each linear amendment against the same parent and require a new seal.

    A correction after graph generation must restore the base products before
    resealing. Publication must preserve the complete final candidate tree.
    """
    base = snapshot(BASE)
    parent, steps = BASE, []
    for expected, record in zip(PROOF_HISTORY, records):
        require(list(record) == [expected, parent], "Unexpected native proof history")
        steps.append({"commit": expected, "parents": [parent], "kind": "proof"})
        parent = expected
    require(parent == PROOF, "Missing ordered proof revision")
    previous = proof = snapshot(PROOF)
    require(proof.keys() == base.keys() | PROOF_FILES and PROOF_FILES.isdisjoint(base)
            and all(proof[path] == base[path] for path in base), "Proof scope differs")
    kind = "proof"
    for commit, *parents in records[len(PROOF_HISTORY):]:
        current = snapshot(commit)
        if kind == "authored":
            require(parents == [parent] and current == {**previous, SELF: sealed}, "Invalid native tensor seal")
            kind = "seal"
        elif kind == "seal" and parents == [parent] and current.get(SELF) == previous[SELF]:
            require(integrated.generated_delta(previous, current, active), "Empty graph refresh")
            kind = "generated"
        elif kind in {"seal", "generated"} and parents == [BASE, parent]:
            require(current == previous and commit == head, "Publication changed the candidate")
            kind = "publication"
        else:
            require(parents == [parent] and parent != authored and kind in {"proof", "seal", "generated"},
                    "Unexpected native tensor parent")
            check_authored(base, current, read)
            require(all(current[p] == proof[p] for p in PROOF_FILES), "Checked proof bytes differ")
            sealed = row(ci.seal(read(current, SELF), commit))
            kind = "authored"
        steps.append({"commit": commit, "parents": parents, "kind": kind})
        previous, parent = current, commit
    require(parent == head and kind in {"seal", "generated", "publication"} and
            [s["commit"] for s in steps if s["kind"] == "authored"][-1] == authored,
            "Missing or superseded native tensor seal")
    return steps, previous


def inspect(repo, head):
    require(AUTHORED != "0" * 40, "Unsealed native tensor verification")
    git(repo, "merge-base", "--is-ancestor", AUTHORED, head)
    require(value(repo, "rev-parse", PROOF + "^{tree}") == PROOF_TREE, "Ordered proof tree differs")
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
                  path_policy=sha256(blob(repo, current, SELF)).hexdigest(), native_tensor_epoch=SCHEMA,
                  native_tensor_baseline=BASE, native_tensor_proof=PROOF, native_tensor_authored=AUTHORED, native_tensor_transitions=steps,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if current[p] != legacy[p])})
    return report

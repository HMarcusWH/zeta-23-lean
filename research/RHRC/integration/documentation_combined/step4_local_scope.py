"""Authenticate the ten December research deltas and their standalone supporting Lean sources."""

from hashlib import sha1, sha256
import json
from pathlib import PurePosixPath
import re


BASE = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
BASE_TREE = "dcc6826a53ded515ac119e8e3b0c81c348c8fb75"
BASE_POLICY = "6f7c4556e7ed29c9c3b2cea426723fbbbff242bd049a66e62b08915f5a5cf058"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_local_scope.py"
TEST = PREFIX + "test_step4_local_scope.py"
POLICY = PREFIX + "STEP4_LOCAL_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
GRAPH = "research/RHRC/graph/FILE_CLASSES.json"
SEMANTICS = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"
LEAN = "Zeta23/Step4Compression/Native/LocalScale.lean"
MODULE = LEAN.removesuffix(".lean").replace("/", ".")
BLOCK_LEAN = "Zeta23/Step4Compression/Native/ReciprocalBlocks.lean"
BLOCK_MODULE = BLOCK_LEAN.removesuffix(".lean").replace("/", ".")
DUAL_LEAN = "Zeta23/Step4Compression/Native/ScalarDual.lean"
DUAL_MODULE = DUAL_LEAN.removesuffix(".lean").replace("/", ".")
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
EDITS = frozenset({GRAPH, SEMANTICS, DISPATCHER})
PAYLOAD = "research/step4-local-20261212/"
BLOCK_FILES = frozenset(PAYLOAD + "blocks/" + name for name in (
    "Blocks.tex", "Uniform.md", "cutoff.md", "literature.md",
    "matrix.md", "theta.md", "ramp.md", "Szego.md", "Dual.md", "checks.py",
))
SCHEMA = "RHRC_STEP4_LOCAL_RESEARCH_V1"
REGULAR = ("100644", "blob")
UNSEALED = "0" * 64
POLICY_SHA256 = "e965e0f91a15baed9aaf2582bf39e0fb3232dba7916c27aa36c97cf6ec76cc8f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def row(raw):
    # This project uses SHA-1 Git object IDs. Computing a blob ID does not write it.
    return (*REGULAR, sha1(b"blob %d\0" % len(raw) + raw).hexdigest())


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8") + b"\n"


def file_classes(added):
    require({SELF, POLICY, TEST, LEAN} < set(added), "Missing local support files or research payload")
    classes = {SELF: "RESEARCH_EXECUTABLE", TEST: "RESEARCH_EXECUTABLE",
               POLICY: "REGISTRY", LEAN: "LEAN_SOURCE"}
    blocks = {p for p in added if p.startswith(PAYLOAD + "blocks/")}
    if blocks or BLOCK_LEAN in added:
        require(blocks == BLOCK_FILES and BLOCK_LEAN in added,
                "Expected the exact block research files and supporting module")
        classes[BLOCK_LEAN] = "LEAN_SOURCE"
    dual = {p for p in added if p.startswith(PAYLOAD + "dual/") or p == DUAL_LEAN}
    if dual:
        require(dual == DUAL_ADDED and BLOCK_LEAN in added,
                "Expected the exact dual research inventory and inherited modules")
        if DUAL_LEAN in DUAL_ADDED:
            classes[DUAL_LEAN] = "LEAN_SOURCE"
    descent = {p for p in added if p.startswith(PAYLOAD + "descent/")}
    if descent:
        require(descent == DESCENT_ADDED and dual == DUAL_ADDED,
                "Expected the exact descent research inventory and inherited dual source")
    seen = {}
    for path in sorted(set(added) - classes.keys()):
        require(path.startswith(PAYLOAD), "Addition outside research package: " + path)
        parts = path.split("/")
        for i, part in enumerate(parts):
            require(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", part) and not part.endswith("."),
                    "Invalid research path: " + path)
            key = "/".join(parts[:i + 1])
            require(seen.setdefault(key.casefold(), key) == key, "Research path case alias")
        suffix = PurePosixPath(path).suffix
        if suffix in (".md", ".txt", ".tex"):
            kind = "DOCUMENTATION"
        elif suffix in (".py", ".sh", ".js", ".mjs", ".cpp"):
            kind = "RESEARCH_EXECUTABLE"
        elif suffix in (".json", ".csv") or parts[-1] == "SHA256SUMS":
            kind = "RESEARCH_FIXTURE"
        else:
            raise ValueError("Unsupported local file: " + path)
        classes[path] = kind
    return classes


def dispatcher_postimage(before):
    marker = b'    r3_anchor = "fcb5e2c969438028371679b9f441eeba872383f3"\n'
    require(before.count(marker) == 1, "Round 3 dispatcher preimage differs")
    insert = f'''    local_base = "{BASE}"
    if head != local_base and composition_ancestor(local_base):
        from . import step4_local_scope
        return step4_local_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_LOCAL_SCOPE.json" not in tree(repo, head),
            "Unreviewed local research successor marker")

'''.encode("ascii")
    return before.replace(marker, insert + marker)


def encode(data):
    return json.dumps(data, ensure_ascii=False, indent=2).encode("utf-8") + b"\n"


def standalone_roles(with_blocks, *, with_dual=False):
    roles = {MODULE: ROLE}
    if with_blocks:
        roles[BLOCK_MODULE] = ROLE
    if with_dual:
        require(with_blocks and DUAL_LEAN in DUAL_ADDED, "Unexpected dual module role")
        roles[DUAL_MODULE] = ROLE
    return roles


def semantics_postimage(before, *, with_blocks=False, with_dual=False):
    semantics = json.loads(before)
    require(encode(semantics) == before, "Inherited semantics serialization differs")
    roles = standalone_roles(with_blocks, with_dual=with_dual)
    for group in ("standalone_module_roles", "reachable_module_roles"):
        require(roles.keys().isdisjoint(semantics[group]), "Local module would replace an inherited role")
    semantics["standalone_module_roles"].update(roles)
    return encode(semantics)


def graph_postimage(before, classes):
    require(classes == file_classes(classes), "Local graph classes differ")
    graph = json.loads(before)
    require(encode(graph) == before, "Inherited graph serialization differs")
    ids = {rule["id"] for rule in graph["rules"]}
    rules = []
    for kind in sorted(set(classes.values())):
        key = "step4_local_20261212_" + kind.lower()
        require(kind in graph["classes"] and key not in ids, "Invalid local graph rule")
        names = sorted(path for path, group in classes.items() if group == kind)
        rules.append({"file_class": kind, "id": key,
                      "pattern": r"\A(?:" + "|".join(map(re.escape, names)) + r")\Z",
                      "trust_zone": "AUXILIARY_FORMALIZATION" if kind == "LEAN_SOURCE" else "AUDIT_ONLY"})
    graph["rules"] = rules + graph["rules"]
    return encode(graph)


def manifest(added, edits, template):
    classes = file_classes(added)
    require(set(edits) == EDITS, "Unexpected local edits")
    require(template.count(pin(UNSEALED)) == 1, "Malformed local validator template")
    # The policy hashes the template with a zeroed pin. The installed validator
    # then pins the canonical policy bytes. Neither object includes its own hash.
    return canonical({
        "schema": SCHEMA, "base": BASE, "base_tree": BASE_TREE,
        "round3_policy_sha256": BASE_POLICY,
        "validator_template_sha256": sha256(template).hexdigest(),
        "added": {p: list(added[p]) for p in classes if p not in (SELF, POLICY)},
        "edited": {p: {"before": list(old), "after": list(new)}
                   for p, (old, new) in edits.items()},
        "file_classes": classes,
        "standalone_module_roles": standalone_roles(
            BLOCK_LEAN in classes, with_dual=DUAL_LEAN in classes),
        "proof_acceptance": False, "canonical_admission": False,
    })


def verify_delta(before, current, mutable, read_before, read_current, digest):
    require(before.keys() <= current.keys(), "Deleted historical path")
    added = {p: current[p] for p in current.keys() - before.keys()}
    classes = file_classes(added)
    require(mutable <= before.keys() and not mutable.intersection(EDITS),
            "Overlapping generated product inventory")
    changed = {p for p in before if before[p] != current[p]}
    require(EDITS <= changed <= mutable | EDITS,
            "Unexpected change to inherited source or protected product")
    require(all(current[p][:2] == REGULAR for p in changed | added.keys()),
            "Local changes require regular non-executable Git blobs")
    require(digest != UNSEALED and re.fullmatch(r"[0-9a-f]{64}", digest),
            "Unsealed local research validator")
    raw = read_current(POLICY)
    require(sha256(raw).hexdigest() == digest, "Local policy digest differs")
    validator = read_current(SELF)
    require(validator.count(pin(digest)) == 1, "Local validator pin differs")
    template = validator.replace(pin(digest), pin(UNSEALED))
    require(read_current(GRAPH) == graph_postimage(read_before(GRAPH), classes),
            "Unexpected graph changes")
    require(read_current(SEMANTICS) == semantics_postimage(
                read_before(SEMANTICS), with_blocks=BLOCK_LEAN in classes,
                with_dual=DUAL_LEAN in classes),
            "Unexpected semantic role changes")
    require(read_current(DISPATCHER) == dispatcher_postimage(read_before(DISPATCHER)),
            "Unexpected dispatcher changes")
    edits = {p: (before[p], current[p]) for p in EDITS}
    require(raw == manifest(added, edits, template), "Local policy inventory or template differs")
    return set(added)


FIRST = "6f5ce1176e24318a6fb45ce51a22b02a421fa905"
FIRST_TREE = "bf893116cf72a4db6bbbacc6d9c57a5cff1f94aa"
FIRST_POLICY = "53b3e9c4fbac6da7655dd5cf560e83657197d715e3967bf8b6786fd2b1702744"
MOVING_DOCS = frozenset(PAYLOAD + "local/proofs/" + name + ".md"
                        for name in ("Moving", "LargeWidth", "Prediction", "Insufficiency"))
MOVING_ADDED = MOVING_DOCS | {PAYLOAD + "local/native/verify_moving.py"}
MOVING_EDITS = {GRAPH, POLICY, SELF, TEST, PAYLOAD + "README.md",
                PAYLOAD + "SHA256SUMS", PAYLOAD + "check.py"}


def check_moving_delta(first, second):
    require(first.keys() <= second.keys() and second.keys() - first.keys() == MOVING_ADDED,
            "Unexpected moving research paths")
    require({p for p in first if first[p] != second[p]} == MOVING_EDITS,
            "Unexpected change to first research source")


SECOND = "80c96ca966840a52b69e89ea35f5ffe238b97a6a"
SECOND_TREE = "4fd88c0db91c803d99d3410a14ad9520032d8ba1"
SECOND_POLICY = "8e47beb838d972db116db49ff146f2ed91091c392527830fe66c0c177cb85a06"
TRANSFER_ADDED = frozenset(PAYLOAD + "transfer/" + name for name in (
    "Bridge.md", "Leakage.md", "Matrix.md", "Radical.md", "verify_bridge.py", "leakage_checks.py",
))
TRANSFER_EDITS = frozenset(MOVING_EDITS)


def check_transfer_delta(second, third):
    require(second.keys() <= third.keys() and third.keys() - second.keys() == TRANSFER_ADDED,
            "Unexpected transfer research paths")
    require({p for p in second if second[p] != third[p]} == TRANSFER_EDITS,
            "Unexpected change to moving research source")


THIRD = "7f18f7cb4066a1837740f3c6b7491fbd575ca9a0"
THIRD_TREE = "f7400fd54c4571f7aa80ac6c8f018e9606487846"
THIRD_POLICY = "df1af4269743450f80b78d1bbe9f01be2361749a21699c409a6139635c746b6a"
BLOCK_ADDED = BLOCK_FILES | {BLOCK_LEAN}
BLOCK_EDITS = TRANSFER_EDITS | {SEMANTICS}


def check_block_delta(third, fourth):
    require(third.keys() <= fourth.keys() and fourth.keys() - third.keys() == BLOCK_ADDED,
            "Unexpected block research paths")
    require({p for p in third if third[p] != fourth[p]} == BLOCK_EDITS,
            "Unexpected change to transfer research source")


FOURTH = "35137e965b8f463304a1c39f150bc6beeb76ab4a"
FOURTH_TREE = "4bf9446cb1cb924c2c7a5fc2b766db6e55b2fd4f"
FOURTH_POLICY = "aff9867d494ca9bd60667adefc50c37faa89fc8ddc61db0f8f602da9af27d259"
ORIGIN_ADDED = frozenset(PAYLOAD + "origin/" + name for name in (
    "Integer.md", "entropy.md", "endpoint.md", "replace.md", "Band.md", "checks.py", "lattice.md",
))
ORIGIN_EDITS = TRANSFER_EDITS


def check_origin_delta(fourth, fifth):
    require(fourth.keys() <= fifth.keys() and fifth.keys() - fourth.keys() == ORIGIN_ADDED,
            "Unexpected origin research paths")
    require({p for p in fourth if fourth[p] != fifth[p]} == ORIGIN_EDITS,
            "Unexpected change to block research source")


FIFTH = "5dc6dad4bce4b1fe1da777c2675132d31b324e95"
FIFTH_TREE = "55e14bf97ed8ecb88f8fc1c18505185664c19d2c"
FIFTH_POLICY = "4ab3762ca1fdcfdd067140728b55bfd2c7a9b0d5aeed354b514a3ccc951f2b9c"
ENCABULATOR_ADDED = frozenset(PAYLOAD + "encabulator/" + name for name in (
    "README.md", "filter/Filter.md", "filter/run.py", "products/Products.md",
    "products/checks.mjs", "ramp/Oscillation.md", "ramp/checks.py",
    "weil/Stencil.md", "weil/verify_stencil.py",
))
ENCABULATOR_EDITS = frozenset({GRAPH, POLICY, SELF, TEST, PAYLOAD + "README.md", PAYLOAD + "SHA256SUMS"})


def check_encabulator_delta(fifth, sixth):
    require(fifth.keys() <= sixth.keys() and sixth.keys() - fifth.keys() == ENCABULATOR_ADDED,
            "Unexpected Encabulator research paths")
    require({p for p in fifth if fifth[p] != sixth[p]} == ENCABULATOR_EDITS,
            "Unexpected change to origin research source")


SIXTH = "fbd709b59a68254afde03470072449ed5ec35063"
SIXTH_TREE = "e8ac7df41c9aa7ad817ab0a2d9a953973c22c46b"
SIXTH_POLICY = "53cc2203c9eeed551fc98e795b6f6c6901a5064d2dcecbb1875b93daabed1365"
SPECTRAL_NAMES = (
    "README.md",
    "jet/Orders.md",
    "jet/replay.py",
    "matrix/Index.md",
    "matrix/check_index.py",
    "boot/Barrier.md",
    "cayley/Pivot.md",
    "cayley/checks.mjs",
    "cayley/enclosures.py",
    "sign/Events.md",
    "sign/checks.py",
)
SPECTRAL_ADDED = frozenset(PAYLOAD + "spectral/" + name for name in SPECTRAL_NAMES)
SPECTRAL_EDITS = ENCABULATOR_EDITS


def check_spectral_delta(sixth, seventh):
    require(sixth.keys() <= seventh.keys() and seventh.keys() - sixth.keys() == SPECTRAL_ADDED,
            "Unexpected spectral research paths")
    require({p for p in sixth if sixth[p] != seventh[p]} == SPECTRAL_EDITS,
            "Unexpected change to Encabulator research source")


SEVENTH = "5774053f87531ae3a71701164fbbfeafbb82bce5"
SEVENTH_TREE = "b4969158f4ea561fa6fa202064cf39cbb11e243b"
SEVENTH_POLICY = "beaa6c4749db507278159cac4a7397cc82f6a51de02a7a5e1c17134e417950fb"
STRICT_ADDED = frozenset(PAYLOAD + "spectral/jet/" + name for name in ("Strict.md", "strict.py"))
STRICT_EDITS = SPECTRAL_EDITS


def check_strict_delta(seventh, eighth):
    require(seventh.keys() <= eighth.keys() and eighth.keys() - seventh.keys() == STRICT_ADDED,
            "Unexpected strict jet research paths")
    require({p for p in seventh if seventh[p] != eighth[p]} == STRICT_EDITS,
            "Unexpected change to spectral research source")


EIGHTH = "45fb1d66755958bf5b1eb91840dc40c7f8334e84"
EIGHTH_TREE = "3af96973b8333f2f5629da6eeab77fe289dfad9b"
EIGHTH_POLICY = "2fb9927607663546cbe48c425b7f34f2f2e71d38bceea80dfc695b78fd4c6fce"
DUAL_NAMES = (
    "README.md",
    "Scalar.md",
    "Transfer.md",
    "analytic/Analysis.md",
    "audit/Audit.md",
    "audit/check_quartets.py",
    "audit/checked.txt",
    "cone.py",
    "contour/Contour.md",
    "contour/sample.py",
    "contour/samples.txt",
    "contour/upper.py",
    "contour/upper.txt",
    "mesh/Mesh.md",
    "mesh/oracle.py",
    "mesh/records/hidden.json",
    "mesh/records/results.csv",
    "mesh/records/summary.json",
    "mesh/replay.mjs",
    "mesh/run.py",
    "mesh/source.py",
    "operator/Native.md",
    "replay.sh",
    "source/Source.md",
    "source/source.py",
    "source/source.txt",
)
DUAL_FILES = frozenset(PAYLOAD + "dual/" + name for name in DUAL_NAMES)
DUAL_ADDED = DUAL_FILES | {DUAL_LEAN}
DUAL_EDITS = STRICT_EDITS | {SEMANTICS}


def check_dual_delta(eighth, ninth):
    require(eighth.keys() <= ninth.keys() and ninth.keys() - eighth.keys() == DUAL_ADDED,
            "Unexpected dual research paths")
    require({p for p in eighth if eighth[p] != ninth[p]} == DUAL_EDITS,
            "Unexpected change to strict jet research source")


NINTH = "6a447779cdcfbeb2d7513f2f4e2993065aeb4244"
NINTH_TREE = "1d592bc82dec55c0855d8347b6f98a1942bee133"
NINTH_POLICY = "da534b84419882682dd3f1c849b3714be693ce23ef3c93ff03c77488a9370162"
DESCENT_NAMES = (
    "README.md",
    "average/Average.md",
    "average/interpolate.py",
    "average/record.json",
    "filter/Filter.md",
    "filter/Slopes.md",
    "filter/records/intervals.json",
    "filter/results.txt",
    "filter/test.py",
    "moments/Moments.md",
    "moments/moments.py",
    "moments/moments.txt",
    "multi/History.md",
    "multi/records/bounds.json",
    "multi/records/summary.json",
    "multi/replay.mjs",
    "multi/replay.py",
    "multi/results.txt",
    "native.py",
    "native.txt",
    "replay.sh",
    "scattering/Scattering.md",
    "scattering/checks.py",
    "scattering/checks.txt",
    "tilt/Descent.md",
    "tilt/Theta.md",
    "xi/Xi.md",
    "xi/fixed.json",
    "xi/replay.py",
    "xi/replay.txt",
    "xi/xi.json",
    "xi/xi.py",
)
DESCENT_ADDED = frozenset(PAYLOAD + "descent/" + name for name in DESCENT_NAMES)
DESCENT_EDITS = STRICT_EDITS


def check_descent_delta(ninth, tenth):
    require(DESCENT_NAMES and len(DESCENT_ADDED) == len(DESCENT_NAMES),
            "Empty or repeated descent research path")
    require(ninth.keys() <= tenth.keys() and tenth.keys() - ninth.keys() == DESCENT_ADDED,
            "Unexpected descent research paths")
    require({p for p in ninth if ninth[p] != tenth[p]} == DESCENT_EDITS,
            "Unexpected change to dual research source")


def inspect(repo, head):
    from . import step4_r3_scope as r3
    from ..documentation_2026_11_26.archive_scope import git, tree

    require(head != BASE, "Expected a local successor of the preserved base")
    git(repo, "merge-base", "--is-ancestor", BASE, head)
    report = r3.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == BASE_POLICY and report["proof_acceptance"] is False
            and report["step4_proof_acceptance"] is False and report["canonical_admission"] is False
            and report["independent_approval"] is False, "Local predecessor identity or authority differs")

    # Reuse the exact Round 3 generated-product restrictions, including the
    # intersection with protected sources and original anchor changes.
    anchor, inherited, protected = r3.anchor_state(repo)
    legacy, active, shards, _ = r3.canonical_context(repo, anchor)
    frozen = protected | inherited["added"].keys() | inherited["edited"].keys()
    mutable = active - shards - frozen

    # Authenticate the nine sealed predecessors and their direct descent successor.
    # A later canonical materialization may change only the permitted products.
    lineage = git(repo, "rev-list", "--ancestry-path", "--reverse", "--topo-order",
                  BASE + ".." + head).decode("ascii").splitlines()
    expected = [FIRST, SECOND, THIRD, FOURTH, FIFTH, SIXTH, SEVENTH, EIGHTH, NINTH]
    require(len(lineage) >= 10 and lineage[:9] == expected
            and r3.value(repo, "show", "-s", "--format=%P", FIRST) == BASE
            and r3.value(repo, "rev-parse", FIRST + "^{tree}") == FIRST_TREE
            and r3.value(repo, "show", "-s", "--format=%P", SECOND) == FIRST
            and r3.value(repo, "rev-parse", SECOND + "^{tree}") == SECOND_TREE
            and r3.value(repo, "show", "-s", "--format=%P", THIRD) == SECOND
            and r3.value(repo, "rev-parse", THIRD + "^{tree}") == THIRD_TREE
            and r3.value(repo, "show", "-s", "--format=%P", FOURTH) == THIRD
            and r3.value(repo, "rev-parse", FOURTH + "^{tree}") == FOURTH_TREE
            and r3.value(repo, "show", "-s", "--format=%P", FIFTH) == FOURTH
            and r3.value(repo, "rev-parse", FIFTH + "^{tree}") == FIFTH_TREE
            and r3.value(repo, "show", "-s", "--format=%P", SIXTH) == FIFTH
            and r3.value(repo, "rev-parse", SIXTH + "^{tree}") == SIXTH_TREE
            and r3.value(repo, "show", "-s", "--format=%P", SEVENTH) == SIXTH
            and r3.value(repo, "rev-parse", SEVENTH + "^{tree}") == SEVENTH_TREE
            and r3.value(repo, "show", "-s", "--format=%P", EIGHTH) == SEVENTH
            and r3.value(repo, "rev-parse", EIGHTH + "^{tree}") == EIGHTH_TREE
            and r3.value(repo, "show", "-s", "--format=%P", NINTH) == EIGHTH
            and r3.value(repo, "rev-parse", NINTH + "^{tree}") == NINTH_TREE
            and r3.value(repo, "show", "-s", "--format=%P", lineage[9]) == NINTH,
            "Expected the nine preserved research sources and their direct descent successor")
    before = tree(repo, BASE)
    first = tree(repo, FIRST)
    verify_delta(before, first, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, first, p), FIRST_POLICY)
    second = tree(repo, SECOND)
    check_moving_delta(first, second)
    verify_delta(before, second, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, second, p), SECOND_POLICY)
    third = tree(repo, THIRD)
    check_transfer_delta(second, third)
    verify_delta(before, third, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, third, p), THIRD_POLICY)
    fourth = tree(repo, FOURTH)
    check_block_delta(third, fourth)
    verify_delta(before, fourth, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, fourth, p), FOURTH_POLICY)
    fifth = tree(repo, FIFTH)
    check_origin_delta(fourth, fifth)
    verify_delta(before, fifth, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, fifth, p), FIFTH_POLICY)
    sixth = tree(repo, SIXTH)
    check_encabulator_delta(fifth, sixth)
    verify_delta(before, sixth, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, sixth, p), SIXTH_POLICY)
    seventh = tree(repo, SEVENTH)
    check_spectral_delta(sixth, seventh)
    verify_delta(before, seventh, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, seventh, p), SEVENTH_POLICY)
    eighth = tree(repo, EIGHTH)
    check_strict_delta(seventh, eighth)
    verify_delta(before, eighth, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, eighth, p), EIGHTH_POLICY)
    ninth = tree(repo, NINTH)
    check_dual_delta(eighth, ninth)
    verify_delta(before, ninth, set(), lambda p: r3.blob(repo, before, p),
                 lambda p: r3.blob(repo, ninth, p), NINTH_POLICY)
    sealed = tree(repo, lineage[9])
    check_descent_delta(ninth, sealed)
    added = verify_delta(before, sealed, set(), lambda p: r3.blob(repo, before, p),
                         lambda p: r3.blob(repo, sealed, p), POLICY_SHA256)
    current = sealed if head == lineage[9] else tree(repo, head)
    if current is not sealed:
        verify_delta(before, current, mutable, lambda p: r3.blob(repo, before, p),
                     lambda p: r3.blob(repo, current, p), POLICY_SHA256)

    added |= set(report["delta"]["added"])
    edited = (set(report["delta"]["edited"]) | EDITS) - added
    report.update(checked_commit=head, checked_tree=r3.value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, local_source_epoch=SCHEMA, local_predecessor=BASE,
                  moving_predecessor=FIRST, moving_predecessor_path_policy=FIRST_POLICY,
                  transfer_predecessor=SECOND, transfer_predecessor_tree=SECOND_TREE,
                  transfer_predecessor_path_policy=SECOND_POLICY, transfer_authored=lineage[2],
                  block_predecessor=THIRD, block_predecessor_tree=THIRD_TREE,
                  block_predecessor_path_policy=THIRD_POLICY, block_authored=lineage[3],
                  origin_predecessor=FOURTH, origin_predecessor_tree=FOURTH_TREE,
                  origin_predecessor_path_policy=FOURTH_POLICY, origin_authored=lineage[4],
                  encabulator_predecessor=FIFTH, encabulator_predecessor_tree=FIFTH_TREE,
                  encabulator_predecessor_path_policy=FIFTH_POLICY, encabulator_authored=lineage[5],
                  spectral_predecessor=SIXTH, spectral_predecessor_tree=SIXTH_TREE,
                  spectral_predecessor_path_policy=SIXTH_POLICY, spectral_authored=lineage[6],
                  strict_predecessor=SEVENTH, strict_predecessor_tree=SEVENTH_TREE,
                  strict_predecessor_path_policy=SEVENTH_POLICY, strict_authored=lineage[7],
                  dual_predecessor=EIGHTH, dual_predecessor_tree=EIGHTH_TREE,
                  dual_predecessor_path_policy=EIGHTH_POLICY, dual_authored=lineage[8],
                  descent_predecessor=NINTH, descent_predecessor_tree=NINTH_TREE,
                  descent_predecessor_path_policy=NINTH_POLICY, descent_authored=lineage[9],
                  local_predecessor_path_policy=BASE_POLICY, local_authored=lineage[0],
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if current[p] != legacy[p])},
                  proof_acceptance=False, step4_proof_acceptance=False, independent_approval=False,
                  canonical_admission=False)
    return report

"""Authenticate an additive continuation of the sealed native foundations.

The exact first native source seal is an immutable parent. Its eight modules,
four consumers, 44-root registry, original specification, and all old receipts
remain byte-exact. Additional reviewed source is a separate unqualified epoch.
This authority separates source preservation from compiler evidence and admission.
"""

import argparse
from copy import deepcopy
from hashlib import sha1, sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess


BASE = "96555f1f47974e1844dbc74b44d289c1f386f297"
BASE_TREE = "469b1b8b576a63eeb8a88b4016f8f437fab4b050"
BASE_POLICY = "799a2e822d9d64003715629a0584ea4fcef7a2f98de6f931a6476f3845e7a771"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_native_continuation_scope.py"
TEST = PREFIX + "test_step4_native_continuation_scope.py"
MANIFEST = PREFIX + "STEP4_NATIVE_CONTINUATION_SOURCE_PRESERVATION.json"
POLICY = PREFIX + "STEP4_NATIVE_CONTINUATION_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
GRAPH = "research/RHRC/graph/FILE_CLASSES.json"
SEMANTICS = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"
EDITS = frozenset({DISPATCHER, GRAPH, SEMANTICS})
REGULAR = ("100644", "blob")
SCHEMA = "RHRC_STEP4_NATIVE_CONTINUATION_SOURCE_V1"
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
UNSEALED = "0" * 64
POLICY_SHA256 = "0000000000000000000000000000000000000000000000000000000000000000"

NATIVE = "Zeta23/Step4Compression/Native/"
MODULES = frozenset(NATIVE + name for name in ('ExactPrefixEnergy/ContinuousMean.lean',
 'ExactPrefixEnergy/DirichletParity.lean',
 'ExactPrefixEnergy/EnergyUpper.lean',
 'ExactPrefixEnergy/FourierPlancherel.lean',
 'ExactPrefixEnergy/Mellin.lean',
 'ExactPrefixEnergy/Plancherel.lean',
 'ExactPrefixEnergy/StepIntegral.lean',
 'ExactPrefixEnergy/ZeroDetector.lean',
 'ExactPrefixEnergy/ZetaBernoulli.lean',
 'TensorComparison/Digits/BitPolynomial.lean',
 'TensorComparison/Digits/Windows/Cancellation.lean',
 'TensorComparison/Digits/Windows/Definitions.lean',
 'TensorComparison/Digits/Windows/Newton.lean',
 'TensorComparison/Digits/Windows/Series.lean',
 'TensorComparison/Digits/Windows/Slope.lean',
 'TensorComparison/Digits/Windows/WindowLaws.lean',
 'TensorComparison/Geometry/PlacedTensor.lean',
 'TensorComparison/Geometry/TensorLaws.lean',
 'TensorComparison/Geometry/TensorOperations.lean',
 'TensorComparison/Geometry/TensorSemiring.lean',
 'TensorComparison/Pressure/DworkFinite.lean',
 'ThetaPrimeBands/EndpointSeparation.lean',
 'ThetaPrimeBands/MeshArithmetic.lean',
 'ThetaPrimeBands/RegularData.lean'))
VERIFY = "verification/round8-native-continuation-20261214/"
FIXTURES = frozenset(VERIFY + name + ".lean" for name in ('BitDworkExpected',
 'EnergyCompletionExpected',
 'EnergyExpected',
 'MellinExpected',
 'PlancherelExpected',
 'PrimeBandsExpected',
 'TensorArrayExpected',
 'TensorOperationsExpected',
 'TensorSemiringExpected',
 'WindowsExpected',
 'ZeroDetectorExpected'))
RESEARCH = "research/round8-native-20261214/continuation/"
PRESERVED_REGISTRY = "verification/round8-native-20261214/FOUNDATIONS_REGISTRY.json"
PRESERVED_REGISTRY_SHA256 = "a28f504fc6792b5fd359bfc654678490eb5fd484c3894c89df95ee9e285a5315"
REGISTRY = VERIFY + "CONTINUATION_REGISTRY.json"
WORKFLOW = ".github/workflows/step4-round8-native-continuation.yml"
REQUIRED_SUPPORT = frozenset({SELF, TEST, MANIFEST, WORKFLOW, REGISTRY,
    VERIFY + "verify_continuation.py", VERIFY + "test_continuation.py", VERIFY + "README.md",
    RESEARCH + "README.md", RESEARCH + "IMPLEMENTATION_STATUS.json"})


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def value(repo, *args):
    return git(repo, *args).decode("utf-8").strip()


def row(raw):
    return (*REGULAR, sha1(b"blob %d\0" % len(raw) + raw).hexdigest())


def blob(repo, rows, path):
    require(path in rows and rows[path][1] == "blob", "Missing native source blob: " + path)
    return git(repo, "cat-file", "blob", rows[path][2])


def encode(data):
    return json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False).encode() + b"\n"


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode() + b"\n"


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def roles(module_paths=None):
    selected = MODULES if module_paths is None else set(module_paths)
    require(selected <= MODULES, "Unreviewed continuation role")
    return {path[:-5].replace("/", "."): ROLE for path in sorted(selected)}


def source_class(path):
    require(isinstance(path, str) and PurePosixPath(path).as_posix() == path
            and not path.startswith("/") and ".." not in PurePosixPath(path).parts
            and not any(ord(character) < 32 for character in path),
            "Invalid native source path")
    if path in MODULES:
        return "LEAN_SOURCE"
    if path in FIXTURES:
        return "RESEARCH_FIXTURE"
    require(not path.endswith(".lean"), "Unreviewed native Lean module or fixture")
    if path in {SELF, TEST, VERIFY + "verify_continuation.py", VERIFY + "test_continuation.py"}:
        return "RESEARCH_EXECUTABLE"
    if path == WORKFLOW:
        return "CI_WORKFLOW"
    if path in {MANIFEST, POLICY, REGISTRY, RESEARCH + "IMPLEMENTATION_STATUS.json"}:
        return "REGISTRY"
    if path in {VERIFY + "README.md", RESEARCH + "README.md", RESEARCH + "UPSTREAM_WINDOW_LICENSE"}:
        return "DOCUMENTATION"
    if path.startswith(RESEARCH + "upstream-windows/") and path.endswith(".lean.txt"):
        return "FROZEN_RESEARCH_DELTA"
    if path == RESEARCH + "evidence/runtime/runtime-members.jsonl":
        return "RESEARCH_RECEIPT"
    if path.startswith(RESEARCH + "evidence/") and path.endswith((".json", ".log", ".txt")):
        return "RESEARCH_RECEIPT"
    if path.startswith(RESEARCH) and path.endswith((".md", ".json")):
        return "DOCUMENTATION" if path.endswith(".md") else "REGISTRY"
    raise ValueError("Unreviewed native support path: " + path)


def check_review(ctx, review):
    require(isinstance(review, dict) and set(review) == {
        "added", "edited", "file_classes", "standalone_module_roles"},
        "Native source review fields differ")
    added, classes = review["added"], review["file_classes"]
    require(isinstance(added, dict) and isinstance(classes, dict)
            and REQUIRED_SUPPORT <= added.keys() and bool(MODULES & added.keys())
            and bool(FIXTURES & added.keys())
            and POLICY not in added and not (added.keys() & ctx["before"].keys()),
            "Native source inventory replaces a baseline path or omits required support")
    require(all(tuple(record[:2]) == REGULAR for record in added.values()),
            "Native additions require regular mode100644 source")
    require(classes == {p: source_class(p) for p in added}
            and set(classes.values()) <= ctx["valid_classes"],
            "Native source class census differs")
    require(review["standalone_module_roles"] == roles(MODULES & added.keys()),
            "Native source must add exactly the reviewed unqualified roles")
    return classes


def check_registry(added, read):
    historical_raw = read(PRESERVED_REGISTRY)
    require(sha256(historical_raw).hexdigest() == PRESERVED_REGISTRY_SHA256,
            "Preserved foundation registry bytes differ")
    historical, candidate = json.loads(historical_raw), json.loads(read(REGISTRY))
    require(candidate.get("schema") == "ROUND8_NATIVE_CONTINUATION_REGISTRY_V1"
            and candidate.get("baseline") == BASE and candidate.get("proof_acceptance") is False
            and candidate.get("closed_work_packages") == []
            and candidate.get("lean") == historical.get("lean")
            and candidate.get("mathlib") == historical.get("mathlib"),
            "Continuation registry epoch/admission differs")
    old_modules = {r["path"]: r["sha256"] for r in historical["modules"]}
    old_fixtures = {r["path"]: r["sha256"] for r in historical["fixtures"]}
    require((len(old_modules), len(old_fixtures), len(historical["roots"])) == (8, 4, 44),
            "Preserved foundation denominator differs")
    require(candidate.get("preserved_scope") == {
        "source_seal": BASE, "registry": PRESERVED_REGISTRY,
        "registry_sha256": PRESERVED_REGISTRY_SHA256,
        "modules": 8, "fixtures": 4, "roots": 44}, "Preserved foundation scope differs")
    for key, old, selected in (("modules", old_modules, MODULES & added.keys()),
                                ("fixtures", old_fixtures, FIXTURES & added.keys())):
        entries = candidate[key]
        actual = {r["path"]: r["sha256"] for r in entries}
        require(len(entries) == len(actual) and set(actual) == set(old) | selected,
                "Continuation registry source/consumer census differs")
        require(all(actual[p] == digest for p, digest in old.items()),
                "Preserved foundation source/consumer changed")
        require(all(actual[p] == sha256(read(p)).hexdigest() for p in selected),
                "Continuation source/consumer digest differs")
    roots = candidate["roots"]
    require([r for r in roots if r["source"] in old_modules] == historical["roots"],
            "Preserved foundation root denominator differs")
    require(len({r["name"] for r in roots}) == len(roots), "Duplicate continuation root")
    require({r["source"] for r in roots} == set(old_modules) | (MODULES & added.keys())
            and {r["fixture"] for r in roots} == set(old_fixtures) | (FIXTURES & added.keys()),
            "Continuation selected source/consumer has no registered root")


def preservation_manifest(ctx):
    return encode({"schema": SCHEMA + "_PRESERVATION", "baseline": BASE,
                   "baseline_tree": BASE_TREE, "baseline_policy_sha256": BASE_POLICY,
                   "preserved_baseline_entries": len(ctx["before"]),
                   "reviewed_shared_postimages": sorted(EDITS),
                   "allowed_additional_native_modules": sorted(MODULES),
                   "allowed_additional_literal_fixtures": sorted(FIXTURES),
                   "preserved_foundation_registry": PRESERVED_REGISTRY,
                   "preserved_foundation_registry_sha256": PRESERVED_REGISTRY_SHA256,
                   "preserved_foundation_modules": 8, "preserved_foundation_fixtures": 4,
                   "preserved_foundation_roots": 44, "preserved_specification_files": 53,
                   "canonical_products": len(ctx["active"]),
                   "protected_canonical_products": len(ctx["active"] - ctx["mutable"]),
                   "mutable_canonical_products": len(ctx["mutable"]),
                   "compiler_qualification": "SEPARATE_EXACT_HEAD_CONTINUATION_RECEIPT_REQUIRED",
                   "generated_freshness": "SEPARATE_CANONICAL_CHECK_REQUIRED",
                   "proof_acceptance": False, "step4_proof_acceptance": False,
                   "canonical_admission": False, "independent_approval": False,
                   "full_round8_proof_complete": False, "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"})


def dispatcher_postimage(before):
    marker = b'    native_round8_base = "ea9772aebc3abed9c655dfa9068ad52c26a3e3ee"\n'
    require(before.count(marker) == 1 and b"from . import step4_native_continuation_scope" not in before,
            "Native continuation dispatcher predecessor differs")
    insertion = f'''    native_continuation_base = "{BASE}"
    if head != native_continuation_base and composition_ancestor(native_continuation_base):
        from . import step4_native_continuation_scope
        return step4_native_continuation_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_NATIVE_CONTINUATION_SCOPE.json" not in tree(repo, head),
            "Unreviewed native continuation source marker")

'''.encode("ascii")
    return before.replace(marker, insertion + marker)


def classification_rules(config):
    return [(re.compile(rule["pattern"]), (rule["file_class"], rule["trust_zone"]))
            for rule in config["rules"]]


def classify(rules, path):
    for pattern, result in rules:
        if pattern.search(path):
            return result
    return None


def graph_postimages(classes_raw, semantics_raw, classes, module_roles, inherited_paths):
    graph, semantics = json.loads(classes_raw), json.loads(semantics_raw)
    require(encode(graph) == classes_raw and encode(semantics) == semantics_raw,
            "Native classification predecessor serialization differs")
    before = deepcopy(graph)
    groups = {}
    for path, kind in sorted({**classes, POLICY: "REGISTRY"}.items()):
        groups.setdefault(kind, []).append(path)
    ids, extra = {r["id"] for r in graph["rules"]}, []
    for kind, paths in sorted(groups.items()):
        rule_id = "step4_native_continuation_20261214_" + kind.lower()
        require(rule_id not in ids, "Native classification rule identity collides")
        extra.append({"file_class": kind, "id": rule_id,
                      "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                      "trust_zone": "AUXILIARY_FORMALIZATION" if kind == "LEAN_SOURCE" else "AUDIT_ONLY"})
    graph["rules"] = extra + graph["rules"]
    old_rules, new_rules = classification_rules(before), classification_rules(graph)
    for path in inherited_paths:
        require(classify(new_rules, path) == classify(old_rules, path),
                "Native classification shadows a baseline path: " + path)
    require(module_roles == roles(MODULES & classes.keys()) and not (module_roles.keys() & (
        semantics["standalone_module_roles"].keys() | semantics["reachable_module_roles"].keys())),
        "Native semantic roles replace or promote an inherited role")
    semantics["standalone_module_roles"].update(module_roles)
    return {GRAPH: encode(graph), SEMANTICS: encode(semantics)}


def context(repo):
    from . import merge_all_scope as integrated
    if integrated._baseline_cache.get() is not None:
        return _context(repo)
    token = integrated._baseline_cache.set({})
    try:
        return _context(repo)
    finally:
        integrated._baseline_cache.reset(token)


def _context(repo):
    from . import step4_native_round8_scope as parent
    from ..documentation_2026_11_26.archive_scope import tree
    require(value(repo, "rev-parse", BASE + "^{tree}") == BASE_TREE
            and parent.POLICY_SHA256 == BASE_POLICY, "Native continuation baseline identity differs")
    report = parent.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == BASE_POLICY and report["native_source_epoch"] == parent.SCHEMA
            and report["native_seal_commit"] == BASE and report["native_live_module_count"] == 8
            and report["native_literal_fixture_count"] == 4
            and report["native_specification_file_count"] == 53
            and all(report.get(k) is False for k in (
                "proof_acceptance", "step4_proof_acceptance", "current_compiler_accepted",
                "canonical_admission", "independent_approval"))
            and all(report.get(k) == "OPEN" for k in ("RH", "C1", "Step4")),
            "Native continuation lacks the exact nonaccepting native source seal")
    prior = parent.context(repo)
    before = tree(repo, BASE)
    require(len(before) == 9354 and len(prior["active"]) == 77 and len(prior["mutable"]) == 61,
            "Native continuation baseline source or canonical census differs")
    require(sha256(blob(repo, before, PRESERVED_REGISTRY)).hexdigest() == PRESERVED_REGISTRY_SHA256,
            "Native continuation historical registry differs")
    return {"report": deepcopy(report), "before": before, "active": prior["active"],
            "mutable": prior["mutable"], "valid_classes": prior["valid_classes"], "legacy": prior["legacy"]}


def postimages(repo, ctx, review):
    classes = check_review(ctx, review)
    result = graph_postimages(blob(repo, ctx["before"], GRAPH), blob(repo, ctx["before"], SEMANTICS),
                              classes, review["standalone_module_roles"], ctx["before"])
    result[DISPATCHER] = dispatcher_postimage(blob(repo, ctx["before"], DISPATCHER))
    return result


def check_authored(ctx, authored, review, images, read):
    check_review(ctx, review)
    before = ctx["before"]
    require(before.keys() <= authored.keys(), "Native source deleted a baseline path")
    added = {p: list(authored[p]) for p in sorted(authored.keys() - before.keys())}
    edited = {p: {"before": list(before[p]), "after": list(authored[p])}
              for p in sorted(before) if authored[p] != before[p]}
    require(review["added"] == added and POLICY not in authored,
            "Native exact added inventory differs or already contains a seal")
    require(set(images) == EDITS and review["edited"] == edited and edited.keys() == EDITS,
            "Native source edited an unreviewed baseline path")
    require(not (edited.keys() & ctx["active"]), "Native authored source changed canonical products")
    require(all(authored[p][:2] == REGULAR for p in added.keys() | edited.keys()),
            "Native source mode differs")
    require(all(authored[p] == row(raw) for p, raw in images.items()),
            "Native shared postimage differs")
    require(authored[MANIFEST] == row(preservation_manifest(ctx)), "Native preservation manifest differs")
    check_registry(added, read)


def expected_parents(parents):
    require(parents == [BASE], "Native authored source needs exactly its immutable native source seal parent")


def policy_for(repo, authored_commit, review, ctx):
    from ..documentation_2026_11_26.archive_scope import tree
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Invalid native authored identity")
    expected_parents(value(repo, "show", "-s", "--format=%P", authored_commit).split())
    authored = tree(repo, authored_commit)
    check_authored(ctx, authored, review, postimages(repo, ctx, review), lambda p: blob(repo, authored, p))
    return authored, {"schema": SCHEMA, "baseline": BASE, "baseline_tree": BASE_TREE,
                      "baseline_policy_sha256": BASE_POLICY, "authored": authored_commit,
                      "authored_tree": value(repo, "rev-parse", authored_commit + "^{tree}"),
                      "reviewed": review,
                      "transitions": {"seal": "POLICY_AND_VALIDATOR_PIN_ONLY",
                                      "generated": "SINGLE_PARENT_MUTABLE_CANONICAL_PRODUCTS_ONLY",
                                      "publication_first_parent": BASE,
                                      "publication_tree": "EXACT_PREVIOUS_CANDIDATE_TREE"},
                      "proof_acceptance": False, "step4_proof_acceptance": False,
                      "canonical_admission": False, "independent_approval": False,
                      "full_round8_proof_complete": False}


def check_sealed(authored, current, mutable, template, read, digest):
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)
            and digest != UNSEALED, "Unsealed native source")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Sealed native source inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR,
            "Sealed native source mode differs")
    require(sha256(read(POLICY)).hexdigest() == digest, "Native source policy digest differs")
    require(template.count(pin(UNSEALED)) == 1 and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Sealed native validator differs")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Sealed native source changed authored, inherited or protected compiler source")
    return changed


def commit_sequence(authored, head, records):
    transitions, previous, published = [], authored, False
    for index, fields in enumerate(records):
        require(isinstance(fields, list) and len(fields) in (2, 3)
                and re.fullmatch(r"[0-9a-f]{40}", fields[0]) and fields[0] != authored
                and fields[0] not in {t["commit"] for t in transitions}, "Native lineage shape differs")
        if index == 0:
            require(fields[1:] == [previous], "Native first successor must be its single-parent seal")
            kind = "seal"
        elif len(fields) == 2:
            require(fields[1] == previous, "Native generated successor has the wrong parent")
            kind = "generated"
        else:
            require(not published and fields[1:] == [BASE, previous],
                    "Native publication has unreviewed parents or repeats")
            published, kind = True, "publication"
        transitions.append({"commit": fields[0], "parents": fields[1:], "kind": kind})
        previous = fields[0]
    require(transitions and previous == head, "Native source lacks its exact sealed continuation")
    return transitions


def check_publication(previous, current):
    require(current == previous, "Native publication changed the reviewed candidate tree")


def check_lineage(repo, authored_commit, head, authored, mutable, template, digest):
    from ..documentation_2026_11_26.archive_scope import tree
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", authored_commit + ".." + head).splitlines()]
    transitions = commit_sequence(authored_commit, head, records)
    previous = authored
    for transition in transitions:
        current = tree(repo, transition["commit"])
        changed = check_sealed(authored, current, set() if transition["kind"] == "seal" else mutable,
                               template, lambda p: blob(repo, current, p), digest)
        if transition["kind"] == "seal":
            require(not changed and current[SELF] != authored[SELF], "Native seal transition differs")
        elif transition["kind"] == "publication":
            check_publication(previous, current)
        previous = current
    return transitions


def inspect(repo, head):
    from ..documentation_2026_11_26.archive_scope import tree
    ctx = context(repo)
    git(repo, "merge-base", "--is-ancestor", BASE, head)
    current = tree(repo, head)
    require(SELF in current and POLICY in current and POLICY_SHA256 != UNSEALED, "Missing native source seal")
    raw = blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Native source policy digest differs")
    policy = json.loads(raw)
    authored, expected = policy_for(repo, policy.get("authored"), policy.get("reviewed"), ctx)
    require(policy == expected and raw == canonical(policy), "Native policy exact identity differs")
    git(repo, "merge-base", "--is-ancestor", policy["authored"], head)
    transitions = check_lineage(repo, policy["authored"], head, authored, ctx["mutable"],
                                blob(repo, authored, SELF), POLICY_SHA256)
    report = ctx["report"]
    added = set(report["delta"]["added"]) | policy["reviewed"]["added"].keys() | {POLICY}
    edited = (set(report["delta"]["edited"]) | EDITS) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, continuation_source_epoch=SCHEMA, continuation_baseline=BASE,
                  continuation_authored=policy["authored"], continuation_seal_commit=transitions[0]["commit"],
                  continuation_generated_successors=[t["commit"] for t in transitions if t["kind"] == "generated"],
                  continuation_publication_transitions=[t for t in transitions if t["kind"] == "publication"],
                  continuation_live_module_count=len(MODULES & policy["reviewed"]["added"].keys()),
                  continuation_literal_fixture_count=len(FIXTURES & policy["reviewed"]["added"].keys()),
                  preserved_foundation_modules=8, preserved_foundation_fixtures=4,
                  preserved_foundation_roots=44, preserved_specification_files=53,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in ctx["active"] if current[p] != ctx["legacy"][p])},
                  proof_acceptance=False, step4_proof_acceptance=False, current_compiler_accepted=False,
                  canonical_admission=False, independent_approval=False, full_round8_proof_complete=False)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("propose", "seal", "check"))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--reviewed", type=Path)
    parser.add_argument("--authored")
    parser.add_argument("--head")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.out.resolve()
    require(output != repo and repo not in output.parents and not output.exists(),
            "Native source output must be new and outside source")
    if args.mode == "check":
        require(args.head is not None, "Missing exact native head")
        output.write_bytes(encode(inspect(repo, args.head)))
        return
    require(args.reviewed is not None, "Missing explicit native source review")
    ctx, review = context(repo), json.loads(args.reviewed.read_bytes())
    if args.mode == "propose":
        products = postimages(repo, ctx, review)
    else:
        authored, policy = policy_for(repo, args.authored, review, ctx)
        template = blob(repo, authored, SELF)
        require(template.count(pin(UNSEALED)) == 1, "Authored native source is already sealed")
        raw = canonical(policy)
        products = {POLICY: raw, SELF: template.replace(pin(UNSEALED), pin(sha256(raw).hexdigest()))}
    output.mkdir(parents=True)
    for path, raw in products.items():
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)


if __name__ == "__main__":
    main()

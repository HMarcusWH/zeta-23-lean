"""Authenticate the additive Round 8 native foundations source epoch.

The emergency composition and both publication merges are immutable parents.
Eight live Lean modules and four literal fixtures are source candidates only.
The original 53-file specification remains a byte-exact research archive. This
authority separates source preservation from compiler evidence and admission.
"""

import argparse
from copy import deepcopy
from hashlib import sha1, sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess


BASE = "ea9772aebc3abed9c655dfa9068ad52c26a3e3ee"
BASE_TREE = "1c768958c7d18b37036d3f760123636c3958f968"
BASE_POLICY = "03919581a607941bbb18a7ae3e3099e57d7aea65637ee31633eca2e058a50244"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_native_round8_scope.py"
TEST = PREFIX + "test_step4_native_round8_scope.py"
MANIFEST = PREFIX + "STEP4_NATIVE_ROUND8_SOURCE_PRESERVATION.json"
POLICY = PREFIX + "STEP4_NATIVE_ROUND8_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
GRAPH = "research/RHRC/graph/FILE_CLASSES.json"
SEMANTICS = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"
EDITS = frozenset({DISPATCHER, GRAPH, SEMANTICS})
REGULAR = ("100644", "blob")
SCHEMA = "RHRC_STEP4_NATIVE_ROUND8_SOURCE_V1"
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
UNSEALED = "0" * 64
POLICY_SHA256 = "0000000000000000000000000000000000000000000000000000000000000000"

NATIVE = "Zeta23/Step4Compression/Native/"
MODULES = frozenset({
    *{NATIVE + "ExactPrefixEnergy/" + name + ".lean" for name in (
        "Source", "Repair", "ParitySums", "Residual", "GramAlgebra", "CoefficientBounds")},
    NATIVE + "ThetaPrimeBands/Scale.lean", NATIVE + "TensorComparison/Digits/FiniteIdentities.lean",
})
VERIFY = "verification/round8-native-20261214/"
FIXTURES = frozenset(VERIFY + name + ".lean" for name in (
    "Round8SourceExpected", "Round8AnalyticExpected", "Round8ScaleExpected", "Round8FiniteExpected"))
RESEARCH = "research/round8-native-20261214/"
SNAPSHOT = RESEARCH + "specification/"
SPEC_MANIFEST = SNAPSHOT + "MANIFEST.sha256"
SPEC_MANIFEST_SHA256 = "8a1c9917b24b03be458f32eb5e15c44aa27ea5a7ef0504f22935c8105a364d9f"
SPEC_ARCHIVE_SHA256 = "8b14f72a7021d29eb60854060dd3fe1a1de110e9171ae30aeb6d558953f6c52b"
WORKFLOW = ".github/workflows/step4-round8-native-foundations.yml"
REQUIRED_SUPPORT = frozenset({SELF, TEST, MANIFEST, WORKFLOW,
    VERIFY + "FOUNDATIONS_REGISTRY.json", VERIFY + "verify_foundations.py",
    VERIFY + "test_foundations.py", VERIFY + "README.md",
    RESEARCH + "SPECIFICATION_SOURCE.json", RESEARCH + "README.md",
    RESEARCH + "IMPLEMENTATION_STATUS.json"})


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


def roles():
    return {path[:-5].replace("/", "."): ROLE for path in sorted(MODULES)}


def source_class(path):
    require(isinstance(path, str) and PurePosixPath(path).as_posix() == path
            and not path.startswith("/") and ".." not in PurePosixPath(path).parts
            and not any(ord(character) < 32 for character in path),
            "Invalid native source path")
    if path in MODULES:
        return "LEAN_SOURCE"
    if path in FIXTURES:
        return "RESEARCH_FIXTURE"
    if path.startswith(SNAPSHOT):
        require(not path.endswith(".lean"), "Specification archive cannot add live Lean source")
        return "FROZEN_RESEARCH_DELTA"
    require(not path.endswith(".lean"), "Unreviewed native Lean module or fixture")
    if path in {SELF, TEST, VERIFY + "verify_foundations.py", VERIFY + "test_foundations.py"}:
        return "RESEARCH_EXECUTABLE"
    if path == WORKFLOW:
        return "CI_WORKFLOW"
    if path in {MANIFEST, POLICY, VERIFY + "FOUNDATIONS_REGISTRY.json",
                RESEARCH + "SPECIFICATION_SOURCE.json", RESEARCH + "IMPLEMENTATION_STATUS.json"}:
        return "REGISTRY"
    if path in {VERIFY + "README.md", RESEARCH + "README.md"}:
        return "DOCUMENTATION"
    if path.startswith(RESEARCH + "audit/") and path.endswith((".md", ".json")):
        return "DOCUMENTATION" if path.endswith(".md") else "REGISTRY"
    if path == RESEARCH + "evidence/runtime/runtime-members.jsonl":
        return "RESEARCH_RECEIPT"
    if path.startswith(RESEARCH + "evidence/") and path.endswith((".json", ".log", ".txt")):
        return "RESEARCH_RECEIPT"
    raise ValueError("Unreviewed native support path: " + path)


def check_review(ctx, review):
    require(isinstance(review, dict) and set(review) == {
        "added", "edited", "file_classes", "standalone_module_roles"},
        "Native source review fields differ")
    added, classes = review["added"], review["file_classes"]
    require(isinstance(added, dict) and isinstance(classes, dict)
            and (MODULES | FIXTURES | REQUIRED_SUPPORT | {SPEC_MANIFEST}) <= added.keys()
            and POLICY not in added and not (added.keys() & ctx["before"].keys()),
            "Native source inventory replaces a baseline path or omits required support")
    require(all(tuple(record[:2]) == REGULAR for record in added.values()),
            "Native additions require regular mode100644 source")
    require(classes == {p: source_class(p) for p in added}
            and set(classes.values()) <= ctx["valid_classes"],
            "Native source class census differs")
    require(review["standalone_module_roles"] == roles(),
            "Native source must add exactly eight unqualified roles")
    return classes


def specification_inventory(raw):
    require(sha256(raw).hexdigest() == SPEC_MANIFEST_SHA256,
            "Original specification manifest bytes differ")
    records = {}
    for line in raw.decode("utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, "Specification manifest row differs")
        path = match[2]
        require(PurePosixPath(path).as_posix() == path and not path.startswith("/")
                and ".." not in PurePosixPath(path).parts and path != "MANIFEST.sha256"
                and path not in records, "Specification manifest path differs")
        records[path] = match[1]
    require(len(records) == 52, "Original specification member count differs")
    return records


def check_specification(added, read):
    records = specification_inventory(read(SPEC_MANIFEST))
    expected = {SNAPSHOT + p for p in records} | {SPEC_MANIFEST}
    require({p for p in added if p.startswith(SNAPSHOT)} == expected,
            "Native specification snapshot must preserve exactly53 original files")
    for path, digest in records.items():
        require(sha256(read(SNAPSHOT + path)).hexdigest() == digest,
                "Original specification member bytes differ: " + path)
    receipt = json.loads(read(RESEARCH + "SPECIFICATION_SOURCE.json"))
    require(receipt == {"archive_members": 53, "archive_sha256": SPEC_ARCHIVE_SHA256,
                       "manifest_members_checked": 52, "proof_acceptance": False,
                       "status": "EXACT_UPLOADED_SPECIFICATION_COPY"},
            "Original specification copy receipt differs")


def preservation_manifest(ctx):
    return encode({"schema": SCHEMA + "_PRESERVATION", "baseline": BASE,
                   "baseline_tree": BASE_TREE, "baseline_policy_sha256": BASE_POLICY,
                   "preserved_baseline_entries": len(ctx["before"]),
                   "reviewed_shared_postimages": sorted(EDITS),
                   "live_native_modules": sorted(MODULES), "literal_fixtures": sorted(FIXTURES),
                   "standalone_module_roles": roles(), "specification_files": 53,
                   "specification_archive_sha256": SPEC_ARCHIVE_SHA256,
                   "specification_manifest_sha256": SPEC_MANIFEST_SHA256,
                   "canonical_products": len(ctx["active"]),
                   "protected_canonical_products": len(ctx["active"] - ctx["mutable"]),
                   "mutable_canonical_products": len(ctx["mutable"]),
                   "compiler_qualification": "SEPARATE_EXACT_HEAD_FOUNDATIONS_RECEIPT_REQUIRED",
                   "generated_freshness": "SEPARATE_CANONICAL_CHECK_REQUIRED",
                   "proof_acceptance": False, "step4_proof_acceptance": False,
                   "canonical_admission": False, "independent_approval": False,
                   "full_round8_proof_complete": False, "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"})


def dispatcher_postimage(before):
    marker = b'    composed_v2_repair = "3dc1cc3f0bceb11f34ac222ca4088a6de350395b"\n'
    require(before.count(marker) == 1 and b"from . import step4_native_round8_scope" not in before,
            "Native dispatcher predecessor differs")
    insertion = f'''    native_round8_base = "{BASE}"
    if head != native_round8_base and composition_ancestor(native_round8_base):
        from . import step4_native_round8_scope
        return step4_native_round8_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_NATIVE_ROUND8_SCOPE.json" not in tree(repo, head),
            "Unreviewed native Round8 source marker")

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
        rule_id = "step4_native_round8_20261214_" + kind.lower()
        require(rule_id not in ids, "Native classification rule identity collides")
        extra.append({"file_class": kind, "id": rule_id,
                      "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                      "trust_zone": "AUXILIARY_FORMALIZATION" if kind == "LEAN_SOURCE" else "AUDIT_ONLY"})
    graph["rules"] = extra + graph["rules"]
    old_rules, new_rules = classification_rules(before), classification_rules(graph)
    for path in inherited_paths:
        require(classify(new_rules, path) == classify(old_rules, path),
                "Native classification shadows a baseline path: " + path)
    require(module_roles == roles() and not (module_roles.keys() & (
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
    from . import step4_research_composition_scope_v2 as parent
    from ..documentation_2026_11_26.archive_scope import tree
    require(value(repo, "rev-parse", BASE + "^{tree}") == BASE_TREE
            and parent.POLICY_SHA256 == BASE_POLICY, "Native baseline identity differs")
    report = parent.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == BASE_POLICY and report["composition_source_epoch"] == parent.SCHEMA
            and len(report["composition_publication_transitions"]) == 2
            and report["composition_publication_transitions"][-1]["commit"] == BASE
            and all(report.get(k) is False for k in (
                "proof_acceptance", "step4_proof_acceptance", "current_compiler_accepted",
                "canonical_admission", "independent_approval"))
            and all(report.get(k) == "OPEN" for k in ("RH", "C1", "Step4")),
            "Native baseline lacks the exact nonaccepting published composition")
    prior = parent.context(repo)
    before = tree(repo, BASE)
    require(len(before) == 9235 and len(prior["active"]) == 77 and len(prior["mutable"]) == 61,
            "Native baseline source or canonical census differs")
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
    check_specification(added, read)


def expected_parents(parents):
    require(parents == [BASE], "Native authored source needs exactly its immutable merged baseline parent")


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
                  path_policy=POLICY_SHA256, native_source_epoch=SCHEMA, native_baseline=BASE,
                  native_authored=policy["authored"], native_seal_commit=transitions[0]["commit"],
                  native_generated_successors=[t["commit"] for t in transitions if t["kind"] == "generated"],
                  native_publication_transitions=[t for t in transitions if t["kind"] == "publication"],
                  native_live_module_count=8, native_literal_fixture_count=4, native_specification_file_count=53,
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

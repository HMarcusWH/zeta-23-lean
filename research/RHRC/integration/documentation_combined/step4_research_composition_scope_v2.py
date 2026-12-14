"""Authenticate the exact current PR333/PR340 research-source composition.

Both parent policies remain immutable. The new authored merge preserves their
source union, except the reviewed classification/dispatch postimages. New
versioned execution adapters are reviewed additions; the historical execution
files remain immutable. A separate seal binds that authored tree. Later generated children
and the two explicitly allowed tree-identical publication merges retain source
authority only; they do not supply compiler or mathematical acceptance.
"""

import argparse
from copy import deepcopy
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess


COMMON = "600018f35a5da7b1c6d51570ea089be75bc88ec0"
COMMON_TREE = "842f39f656d1b250e83ab79d06042f656d1e0e58"
REPAIRED_HEAD = "3dc1cc3f0bceb11f34ac222ca4088a6de350395b"
REPAIRED_TREE = "9ada4093e893f7b28ec29ed163d3e64a34aa79c1"
REPAIRED_POLICY = "2da578f81369de4bba1aefdb184aeedf61dace2fbed169c0f1da8132b29eee31"
RESEARCH = "da429f767bc4bad8d815f7aed2b85982ad15f237"
RESEARCH_TREE = "a09669c0af2a4fb4330abc8a5c91be5dff06d094"
RESEARCH_POLICY = "7a60a3275f61e05d31e39c06290c88cf417c151cedba36b29eaf84141d5d8f67"
ORIGINAL_RESEARCH = "22f55b2e145b5b2c665d023a842163ef700ed67e"
PUBLICATION_BASE = "f6471f0e2027e2aaaca1315e0768826ee01e5840"
PUBLICATION_TREE = "89aef9e06243f00bd8c904f26c28a6906a3539d9"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_research_composition_scope_v2.py"
TEST = PREFIX + "test_step4_research_composition_scope_v2.py"
MANIFEST = PREFIX + "SOURCE_PRESERVATION_V2.json"
POLICY = PREFIX + "STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
GRAPH = "research/RHRC/graph/FILE_CLASSES.json"
SEMANTICS = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"
COLLISIONS = frozenset({GRAPH, DISPATCHER})
REGULAR = ("100644", "blob")
SCHEMA = "RHRC_STEP4_RESEARCH_COMPOSITION_V2"
UNSEALED = "0" * 64
POLICY_SHA256 = "0000000000000000000000000000000000000000000000000000000000000000"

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
    require(path in rows and rows[path][1] == "blob", "Missing source blob: " + path)
    return git(repo, "cat-file", "blob", rows[path][2])


def encode(data):
    return json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False).encode("utf-8") + b"\n"


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8") + b"\n"


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def expected_parents(parents):
    require(parents == [REPAIRED_HEAD, RESEARCH],
            "Composition V2 requires the exact repaired first parent and research second parent")


def source_union(base, repaired, research):
    require(base.keys() <= repaired.keys() and base.keys() <= research.keys(),
            "A composition parent deleted historical source")
    left_new, right_new = repaired.keys() - base.keys(), research.keys() - base.keys()
    require(not (left_new & right_new), "Parent additions collide")
    require(all(repaired[p][:2] == REGULAR for p in left_new)
            and all(research[p][:2] == REGULAR for p in right_new),
            "Composition parent additions require regular source blobs")
    joined, collisions = {}, set()
    for path in repaired.keys() | research.keys():
        old, left, right = base.get(path), repaired.get(path), research.get(path)
        if left is None:
            joined[path] = right
        elif right is None or left == right or right == old:
            joined[path] = left
        elif left == old:
            joined[path] = right
        else:
            collisions.add(path)
            joined[path] = left
    require(collisions == COLLISIONS, "Parent source collision census differs")
    return joined


def preservation_manifest(ctx):
    """Describe the complete pinned parent union without a self-referential seal."""
    base = ctx["base"]

    def parent_delta(parent):
        return {"added": sorted(parent.keys() - base.keys()),
                "edited": sorted(p for p in base if parent[p] != base[p]), "deleted": []}

    conflicts = {p: {label: list(ctx[label][p]) for label in ("base", "repaired", "research")}
                 for p in sorted(COLLISIONS)}
    return encode({"schema": SCHEMA + "_SOURCE_PRESERVATION",
                   "common": {"commit": COMMON, "tree": COMMON_TREE, "entry_count": len(base)},
                   "repaired": {"commit": REPAIRED_HEAD, "tree": REPAIRED_TREE,
                                "policy_sha256": REPAIRED_POLICY,
                                "entry_count": len(ctx["repaired"]),
                                "delta": parent_delta(ctx["repaired"])},
                   "research": {"commit": RESEARCH, "tree": RESEARCH_TREE,
                                "policy_sha256": RESEARCH_POLICY,
                                "original_research": ORIGINAL_RESEARCH,
                                "entry_count": len(ctx["research"]),
                                "delta": parent_delta(ctx["research"])},
                   "source_union_entry_count": len(ctx["joined"]),
                   "parent_source_deletions": [], "conflict_preimages": conflicts,
                   "conflict_postimages": "DETERMINISTIC_VALIDATOR_FUNCTIONS_AND_SEALED_REVIEW",
                   "inherited_semantic_config": {"path": SEMANTICS,
                                                 "record": list(ctx["research"][SEMANTICS]),
                                                 "source": "EXACT_RESEARCH_PARENT_BYTES"},
                   "canonical_products": {"total": len(ctx["active"]),
                                          "protected": len(ctx["active"] - ctx["mutable"]),
                                          "mutable": len(ctx["mutable"]),
                                          "authored_changes": [],
                                          "freshness": "SEPARATE_CANONICAL_CHECK_REQUIRED"},
                   "publication": {"first_parents": [REPAIRED_HEAD, PUBLICATION_BASE],
                                   "exact_candidate_tree_required": True},
                   "proof_acceptance": False, "step4_proof_acceptance": False,
                   "canonical_admission": False, "independent_approval": False,
                   "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"})


def dispatcher_postimage(before):
    marker = f'    repair_v2_base = "{COMMON}"\n'.encode("ascii")
    require(before.count(marker) == 1
            and b"from . import step4_research_composition_scope" not in before,
            "Composition V2 dispatcher predecessor differs")
    insertion = f'''    composed_v2_repair = "{REPAIRED_HEAD}"
    composed_v2_research = "{RESEARCH}"
    if composition_ancestor(composed_v2_repair) and composition_ancestor(composed_v2_research):
        from . import step4_research_composition_scope_v2
        return step4_research_composition_scope_v2.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json" not in tree(repo, head),
            "Unreviewed research composition V2 marker")

    composed_research = "{ORIGINAL_RESEARCH}"
    composed_repair = "{COMMON}"
    if composition_ancestor(composed_research) and composition_ancestor(composed_repair):
        from . import step4_research_composition_scope
        return step4_research_composition_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_SCOPE.json" not in tree(repo, head),
            "Unreviewed research composition marker")

'''.encode("ascii")
    return before.replace(marker, insertion + marker)


def graph_union(base_raw, repaired_raw, research_raw):
    base, repaired, research = (json.loads(raw) for raw in (base_raw, repaired_raw, research_raw))
    for data, raw in ((base, base_raw), (repaired, repaired_raw), (research, research_raw)):
        require(encode(data) == raw, "Parent graph serialization differs")
    require(base.keys() == repaired.keys() == research.keys()
            and all(base[k] == repaired[k] == research[k] for k in base if k != "rules"),
            "Parent classification metadata differs")
    common = base["rules"]
    require(common and len({r["id"] for r in common}) == len(common),
            "Common classification rule identity differs")
    added = []
    ids = {rule["id"] for rule in common}
    for parent in (repaired, research):
        rules = parent["rules"]
        require(len(rules) >= len(common) and rules[-len(common):] == common,
                "Parent rewrote or reordered historical classification rules")
        prefix = rules[:-len(common)]
        for rule in prefix:
            require(rule["id"] not in ids, "Parent classification rule collision")
            ids.add(rule["id"])
        added.extend(prefix)
    result = deepcopy(base)
    result["rules"] = added + common
    return result


def classification_rules(config):
    return [(re.compile(rule["pattern"]), (rule["file_class"], rule["trust_zone"]))
            for rule in config["rules"]]


def classify(rules, path):
    for pattern, result in rules:
        if pattern.search(path):
            return result
    return None


def check_parent_classification(composed, parent, paths):
    after, before = classification_rules(composed), classification_rules(parent)
    for path in paths:
        require(classify(after, path) == classify(before, path),
                "Composition shadows an inherited classification: " + path)


def context(repo):
    # Match the established integrated CLI: share only its immutable historical
    # baseline/archive cache. Source, child, ancestry and class decisions still
    # execute in full. Direct propose/seal calls otherwise reread that archive.
    from . import merge_all_scope as integrated
    if integrated._baseline_cache.get() is not None:
        return _context(repo)
    token = integrated._baseline_cache.set({})
    try:
        return _context(repo)
    finally:
        integrated._baseline_cache.reset(token)


def _context(repo):
    from . import step4_repair_scope_v2 as repaired_scope
    from . import step4_research_composition_scope as research_scope
    from ..documentation_2026_11_26.archive_scope import tree
    require(value(repo, "rev-parse", COMMON + "^{tree}") == COMMON_TREE
            and value(repo, "rev-parse", REPAIRED_HEAD + "^{tree}") == REPAIRED_TREE
            and value(repo, "rev-parse", RESEARCH + "^{tree}") == RESEARCH_TREE
            and value(repo, "rev-parse", PUBLICATION_BASE + "^{tree}") == PUBLICATION_TREE,
            "Composition V2 parent or publication tree differs")
    require(repaired_scope.POLICY_SHA256 == REPAIRED_POLICY
            and research_scope.POLICY_SHA256 == RESEARCH_POLICY,
            "Composition V2 parent policy implementation differs")
    reports = (repaired_scope.inspect(repo, REPAIRED_HEAD), research_scope.inspect(repo, RESEARCH))
    for report, head, digest in zip(reports, (REPAIRED_HEAD, RESEARCH),
                                     (REPAIRED_POLICY, RESEARCH_POLICY)):
        require(report["checked_commit"] == head and report["path_policy"] == digest
                and all(report.get(k) is False for k in (
                    "proof_acceptance", "step4_proof_acceptance", "canonical_admission", "independent_approval"))
                and all(report.get(k) == "OPEN" for k in ("RH", "C1", "Step4")),
                "Composition V2 parent authentication or scientific disposition differs")
    require(reports[0]["repair_source_epoch"] == repaired_scope.SCHEMA
            and reports[1]["composition_source_epoch"] == research_scope.SCHEMA,
            "Composition V2 parent source epoch differs")
    for ancestor in (COMMON, PUBLICATION_BASE):
        git(repo, "merge-base", "--is-ancestor", ancestor, REPAIRED_HEAD)
        git(repo, "merge-base", "--is-ancestor", ancestor, RESEARCH)
    _, _, protected, active, mutable, valid_classes, legacy = repaired_scope.context(repo)
    old_context = research_scope.context(repo)
    require(active == old_context["active"] and mutable == old_context["mutable"]
            and len(active) == 77 and len(mutable) == 61,
            "Composition V2 canonical boundary differs")
    base, repaired, research = (tree(repo, ref) for ref in (COMMON, REPAIRED_HEAD, RESEARCH))
    joined = source_union(base, repaired, research)
    require(len(joined) == 9216, "Composition V2 parent union census differs")
    return {"report": deepcopy(reports[0]), "base": base, "repaired": repaired,
            "research": research, "joined": joined, "active": active, "mutable": mutable,
            "protected": protected, "valid_classes": valid_classes, "legacy": legacy}


def support_classes(ctx, review):
    require(isinstance(review, dict)
            and set(review) == {"added", "edited", "file_classes", "standalone_module_roles"},
            "Composition V2 review field set differs")
    added, classes = review["added"], review["file_classes"]
    require(isinstance(added, dict) and isinstance(classes, dict)
            and classes.keys() == added.keys() and {SELF, TEST, MANIFEST} <= added.keys()
            and POLICY not in added and not (added.keys() & ctx["joined"].keys()),
            "Composition V2 support inventory or classification differs")
    require(review["standalone_module_roles"] == {},
            "Composition V2 cannot introduce or promote mathematical semantic roles")
    require(all(kind in ctx["valid_classes"] for kind in classes.values())
            and classes[SELF] == classes[TEST] == "RESEARCH_EXECUTABLE"
            and classes[MANIFEST] == "REGISTRY"
            and all(kind not in {"LEAN_SOURCE", "LEAN_ROOT"} for kind in classes.values())
            and all(not path.endswith(".lean") for path in added),
            "Composition V2 support cannot add mathematical source")
    require(all(tuple(record[:2]) == REGULAR for record in added.values()),
            "Composition V2 support mode differs")
    return classes


def composition_postimages(repo, ctx, review):
    classes = support_classes(ctx, review)
    raw_base = blob(repo, ctx["base"], GRAPH)
    raw_repaired = blob(repo, ctx["repaired"], GRAPH)
    raw_research = blob(repo, ctx["research"], GRAPH)
    graph = graph_union(raw_base, raw_repaired, raw_research)
    groups = {}
    for path, kind in sorted({**classes, POLICY: "REGISTRY"}.items()):
        groups.setdefault(kind, []).append(path)
    ids = {rule["id"] for rule in graph["rules"]}
    support = []
    for kind, paths in sorted(groups.items()):
        rule_id = "step4_research_composition_v2_20261214_" + kind.lower()
        require(rule_id not in ids, "Composition V2 support classification collision")
        support.append({"file_class": kind, "id": rule_id,
                        "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                        "trust_zone": "AUDIT_ONLY"})
    graph["rules"] = support + graph["rules"]
    check_parent_classification(graph, json.loads(raw_repaired), ctx["repaired"])
    check_parent_classification(graph, json.loads(raw_research), ctx["research"])
    return {GRAPH: encode(graph),
            DISPATCHER: dispatcher_postimage(blob(repo, ctx["repaired"], DISPATCHER))}


def check_authored(ctx, authored, review, postimages):
    support_classes(ctx, review)
    require(set(postimages) == COLLISIONS, "Composition V2 collision postimage census differs")
    joined = ctx["joined"]
    require(joined.keys() <= authored.keys(), "Composition V2 deleted a parent path")
    added = {p: list(authored[p]) for p in sorted(authored.keys() - joined.keys())}
    edited = {p: {"before": list(joined[p]), "after": list(authored[p])}
              for p in sorted(joined) if authored[p] != joined[p]}
    require(review["added"] == added and POLICY not in authored,
            "Composition V2 exact added support inventory differs")
    require(review["edited"] == edited, "Composition V2 exact edited inventory differs")
    require(edited.keys() == COLLISIONS,
            "Composition V2 changes unapproved parent source")
    require(authored[MANIFEST] == row(preservation_manifest(ctx)),
            "Composition V2 source preservation manifest differs")
    require(not (edited.keys() & ctx["active"]), "Composition V2 changed a canonical product")
    require(all(authored[p][:2] == REGULAR for p in added.keys() | edited.keys()),
            "Composition V2 support or adapter mode differs")
    for path, raw in postimages.items():
        require(authored[path] == row(raw), "Composition V2 collision postimage differs: " + path)
    return edited


def policy_for(repo, authored_commit, review, ctx):
    from ..documentation_2026_11_26.archive_scope import tree
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Invalid Composition V2 authored identity")
    expected_parents(value(repo, "show", "-s", "--format=%P", authored_commit).split())
    authored = tree(repo, authored_commit)
    check_authored(ctx, authored, review, composition_postimages(repo, ctx, review))
    return authored, {"schema": SCHEMA, "common": COMMON, "repaired": REPAIRED_HEAD,
                      "repaired_tree": REPAIRED_TREE, "repaired_policy_sha256": REPAIRED_POLICY,
                      "research": RESEARCH, "research_tree": RESEARCH_TREE,
                      "research_policy_sha256": RESEARCH_POLICY,
                      "original_research": ORIGINAL_RESEARCH,
                      "publication_base": PUBLICATION_BASE, "publication_tree": PUBLICATION_TREE,
                      "authored": authored_commit,
                      "authored_tree": value(repo, "rev-parse", authored_commit + "^{tree}"),
                      "transition": {"seal": "POLICY_AND_VALIDATOR_PIN_ONLY",
                                     "generated": "SINGLE_PARENT_MUTABLE_CANONICAL_PRODUCTS_ONLY",
                                     "publication_first_parents": [REPAIRED_HEAD, PUBLICATION_BASE],
                                     "publication_tree": "EXACT_PREVIOUS_CANDIDATE_TREE"},
                      "reviewed": review, "proof_acceptance": False,
                      "step4_proof_acceptance": False, "canonical_admission": False,
                      "independent_approval": False}


def check_sealed(authored, current, mutable, template, read, digest):
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)
            and digest != UNSEALED, "Unsealed Composition V2")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Sealed Composition V2 inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR,
            "Sealed Composition V2 mode differs")
    require(sha256(read(POLICY)).hexdigest() == digest, "Composition V2 policy digest differs")
    require(template.count(pin(UNSEALED)) == 1
            and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Sealed Composition V2 validator differs")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Sealed Composition V2 changed source or a protected canonical shard")
    return changed


def commit_sequence(authored_commit, head, records):
    """Classify the single seal, generated children and two exact publications."""
    transitions, previous, publication_index = [], authored_commit, 0
    for index, fields in enumerate(records):
        require(isinstance(fields, list) and len(fields) in (2, 3)
                and re.fullmatch(r"[0-9a-f]{40}", fields[0])
                and fields[0] != authored_commit
                and fields[0] not in {t["commit"] for t in transitions},
                "Composition V2 lineage commit shape differs")
        if index == 0:
            require(fields[1:] == [previous], "Composition V2 first successor must be its single-parent seal")
            kind = "seal"
        elif len(fields) == 2:
            require(fields[1] == previous, "Composition V2 generated successor has the wrong parent")
            kind = "generated"
        else:
            allowed = (REPAIRED_HEAD, PUBLICATION_BASE)
            require(publication_index < len(allowed)
                    and fields[1:] == [allowed[publication_index], previous],
                    "Composition V2 publication has unreviewed parents or order")
            kind = "publication-pr340" if publication_index == 0 else "publication-main"
            publication_index += 1
        transitions.append({"commit": fields[0], "parents": fields[1:], "kind": kind})
        previous = fields[0]
    require(transitions and previous == head, "Composition V2 has no exact authored-to-sealed continuation")
    return transitions


def check_publication(previous, current):
    require(current == previous, "Composition V2 publication changed the reviewed candidate tree")


def check_lineage(repo, authored_commit, head, authored, mutable, template, digest):
    from ..documentation_2026_11_26.archive_scope import tree
    records = [line.split() for line in value(repo, "rev-list", "--ancestry-path", "--reverse",
               "--topo-order", "--parents", authored_commit + ".." + head).splitlines()]
    transitions = commit_sequence(authored_commit, head, records)
    previous = authored
    for item in transitions:
        current = tree(repo, item["commit"])
        changed = check_sealed(authored, current, set() if item["kind"] == "seal" else mutable,
                               template, lambda p: blob(repo, current, p), digest)
        if item["kind"] == "seal":
            require(not changed and current[SELF] != authored[SELF],
                    "Composition V2 seal must change only the policy and validator pin")
        elif item["kind"].startswith("publication-"):
            check_publication(previous, current)
        previous = current
    return transitions


def inspect(repo, head):
    from ..documentation_2026_11_26.archive_scope import tree
    ctx = context(repo)
    for ancestor in (REPAIRED_HEAD, RESEARCH):
        git(repo, "merge-base", "--is-ancestor", ancestor, head)
    current = tree(repo, head)
    require(SELF in current and POLICY in current and POLICY_SHA256 != UNSEALED,
            "Missing Composition V2 seal")
    raw = blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Composition V2 policy digest differs")
    policy = json.loads(raw)
    authored, expected = policy_for(repo, policy.get("authored"), policy.get("reviewed"), ctx)
    require(policy == expected and raw == canonical(policy), "Composition V2 policy exact identity differs")
    git(repo, "merge-base", "--is-ancestor", policy["authored"], head)
    transitions = check_lineage(repo, policy["authored"], head, authored, ctx["mutable"],
                                blob(repo, authored, SELF), POLICY_SHA256)
    report = ctx["report"]
    added = (set(report["delta"]["added"]) | (ctx["research"].keys() - ctx["base"].keys())
             | policy["reviewed"]["added"].keys() | {POLICY})
    research_edits = {p for p in ctx["base"] if ctx["research"][p] != ctx["base"][p]}
    edited = (set(report["delta"]["edited"]) | research_edits | policy["reviewed"]["edited"].keys()) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, composition_source_epoch=SCHEMA,
                  composition_repaired=REPAIRED_HEAD, composition_research=RESEARCH,
                  composition_original_research=ORIGINAL_RESEARCH,
                  composition_authored=policy["authored"], composition_seal_commit=transitions[0]["commit"],
                  composition_generated_successors=[t["commit"] for t in transitions if t["kind"] == "generated"],
                  composition_publication_transitions=[t for t in transitions if t["kind"].startswith("publication-")],
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in ctx["active"] if current[p] != ctx["legacy"][p])},
                  proof_acceptance=False, step4_proof_acceptance=False,
                  canonical_admission=False, independent_approval=False)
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
            "Composition V2 output must be new and outside source")
    if args.mode == "check":
        require(args.head is not None, "Missing exact candidate head")
        output.write_bytes(encode(inspect(repo, args.head)))
        return
    require(args.reviewed is not None, "Missing explicit reviewed delta")
    ctx, review = context(repo), json.loads(args.reviewed.read_bytes())
    if args.mode == "propose":
        products = composition_postimages(repo, ctx, review)
    else:
        authored, policy = policy_for(repo, args.authored, review, ctx)
        template = blob(repo, authored, SELF)
        require(template.count(pin(UNSEALED)) == 1, "Authored Composition V2 is already sealed")
        raw = canonical(policy)
        products = {POLICY: raw, SELF: template.replace(pin(UNSEALED), pin(sha256(raw).hexdigest()))}
    output.mkdir(parents=True)
    for path, raw in products.items():
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)


if __name__ == "__main__":
    main()

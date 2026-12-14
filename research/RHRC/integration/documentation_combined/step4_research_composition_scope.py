"""DRAFT: authenticate the repaired PR333 source and original PR340 research.

This file is deliberately unconfigured. Fill the three REPAIRED_* identities
only after accepting a concrete repaired predecessor. Install this module,
its tests and the reviewed qualification support in the authored merge, then
seal a separate successor. No command in this module accepts a proof.
"""

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess

BASE = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
RESEARCH = "22f55b2e145b5b2c665d023a842163ef700ed67e"
RESEARCH_TREE = "ca887788558d32af451a8340f8c53c139eb5de67"
RESEARCH_POLICY = "e965e0f91a15baed9aaf2582bf39e0fb3232dba7916c27aa36c97cf6ec76cc8f"
REPAIRED_HEAD = "0000000000000000000000000000000000000000"
REPAIRED_TREE = "0000000000000000000000000000000000000000"
REPAIRED_POLICY = "0000000000000000000000000000000000000000000000000000000000000000"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_research_composition_scope.py"
TEST = PREFIX + "test_step4_research_composition_scope.py"
POLICY = PREFIX + "STEP4_RESEARCH_COMPOSITION_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
GRAPH = "research/RHRC/graph/FILE_CLASSES.json"
SEMANTICS = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"
EDITS = frozenset({DISPATCHER, GRAPH, SEMANTICS})
REGULAR = ("100644", "blob")
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
SCHEMA = "RHRC_STEP4_RESEARCH_COMPOSITION_V1"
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


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def configured():
    for data, width in ((REPAIRED_HEAD, 40), (REPAIRED_TREE, 40), (REPAIRED_POLICY, 64)):
        require(re.fullmatch("[0-9a-f]{" + str(width) + "}", data) is not None
                and data != "0" * width, "Unconfigured repaired predecessor")
    require(REPAIRED_HEAD not in {BASE, RESEARCH}, "A separate repaired predecessor is required")


def expected_parents(parents):
    require(parents == [RESEARCH, REPAIRED_HEAD],
            "Authored composition must preserve the original research first parent and exact repaired second parent")


def source_union(base, repaired, research):
    require(base.keys() <= repaired.keys() and base.keys() <= research.keys(),
            "A parent deleted historical source")
    additions = research.keys() - base.keys()
    require(not (additions & repaired.keys()), "Research addition collides with repaired source")
    require({p for p in base if research[p] != base[p]} == EDITS,
            "Research inherited-source delta differs")
    require(all(research[p][:2] == REGULAR for p in additions),
            "Research additions require regular source blobs")
    return {**repaired, **{p: research[p] for p in additions}}


def dispatcher_postimage(before):
    marker = f'    repair_base = "{BASE}"\n'.encode("ascii")
    require(before.count(marker) == 1
            and b"from . import step4_research_composition_scope" not in before,
            "Composition dispatcher predecessor differs")
    transition = f'''    composed_research = "{RESEARCH}"
    composed_repair = "{REPAIRED_HEAD}"
    if composition_ancestor(composed_research) and composition_ancestor(composed_repair):
        from . import step4_research_composition_scope
        return step4_research_composition_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_SCOPE.json" not in tree(repo, head),
            "Unreviewed research composition marker")

'''.encode("ascii")
    return before.replace(marker, transition + marker)


def context(repo):
    configured()
    from . import step4_repair_scope as repaired_scope
    from . import step4_local_scope as local_scope
    from ..documentation_2026_11_26.archive_scope import tree
    require(value(repo, "rev-parse", REPAIRED_HEAD + "^{tree}") == REPAIRED_TREE
            and value(repo, "rev-parse", RESEARCH + "^{tree}") == RESEARCH_TREE,
            "A composition parent tree differs")
    require(repaired_scope.POLICY_SHA256 == REPAIRED_POLICY
            and local_scope.POLICY_SHA256 == RESEARCH_POLICY, "Parent policy implementation differs")
    reports = (repaired_scope.inspect(repo, REPAIRED_HEAD), local_scope.inspect(repo, RESEARCH))
    for report, head, identity in zip(reports, (REPAIRED_HEAD, RESEARCH),
                                      (REPAIRED_POLICY, RESEARCH_POLICY)):
        require(report["checked_commit"] == head and report["path_policy"] == identity
                and all(report.get(k) is False for k in (
                    "proof_acceptance", "step4_proof_acceptance", "canonical_admission", "independent_approval")),
                "Parent authentication or scientific disposition differs")
    _, base, protected, active, mutable, valid_classes, legacy = repaired_scope.context(repo)
    repaired, research = tree(repo, REPAIRED_HEAD), tree(repo, RESEARCH)
    require(len(research.keys() - base.keys()) == 270, "Original research addition denominator differs")
    joined = source_union(base, repaired, research)
    r3 = repaired_scope.predecessor
    _, inherited, frozen = r3.anchor_state(repo)
    local_mutable = active - r3.integrated.REGISTERED_SHARDS - frozen \
        - inherited["added"].keys() - inherited["edited"].keys()
    require(mutable == local_mutable and len(active) == 77 and len(mutable) == 61,
            "The two parent canonical boundaries differ")
    return {"report": reports[0], "base": base, "repaired": repaired, "research": research,
            "joined": joined, "protected": protected, "active": active, "mutable": mutable,
            "valid_classes": valid_classes, "legacy": legacy,
            "local_scope": local_scope, "repaired_scope": repaired_scope}


def encode(data):
    return json.dumps(data, ensure_ascii=False, indent=2).encode("utf-8") + b"\n"


def composition_postimages(repo, ctx, review):
    from ..opica_composition.canonical import load_bytes
    added, classes, roles = review["added"], review["file_classes"], review["standalone_module_roles"]
    require(SELF in added and TEST in added and POLICY not in added,
            "Composition needs its new validator and tests before sealing")
    require(not (added.keys() & ctx["joined"].keys()), "Added support replaces a parent path")
    require(all(tuple(record[:2]) == REGULAR for record in added.values()), "New support mode differs")
    ctx["repaired_scope"].predecessor.classification(review, added, ctx["valid_classes"])
    require(classes[SELF] == classes[TEST] == "RESEARCH_EXECUTABLE",
            "Composition implementation classification differs")
    local = ctx["local_scope"]
    blob = ctx["repaired_scope"].blob
    local_added = ctx["research"].keys() - ctx["base"].keys()
    graph = load_bytes(local.graph_postimage(blob(repo, ctx["repaired"], GRAPH),
                                           local.file_classes(local_added)))
    semantics = load_bytes(local.semantics_postimage(blob(repo, ctx["repaired"], SEMANTICS),
                                                    with_blocks=True, with_dual=True))
    ids = {rule["id"] for rule in graph["rules"]}
    groups = {}
    for path, kind in sorted({**classes, POLICY: "REGISTRY"}.items()):
        groups.setdefault(kind, []).append(path)
    new_rules = []
    for kind, paths in sorted(groups.items()):
        key = "step4_research_composition_20261214_" + kind.lower()
        require(key not in ids, "Composition classification rule collides")
        new_rules.append({"file_class": kind, "id": key,
                          "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                          "trust_zone": "AUXILIARY_FORMALIZATION"
                          if kind in {"LEAN_ROOT", "LEAN_SOURCE"} else "AUDIT_ONLY"})
    graph["rules"] = new_rules + graph["rules"]
    require(not (roles.keys() & (semantics["standalone_module_roles"].keys()
                                | semantics["reachable_module_roles"].keys())),
            "Composition replaces a parent semantic role")
    semantics["standalone_module_roles"].update(roles)
    return {GRAPH: encode(graph), SEMANTICS: encode(semantics),
            DISPATCHER: dispatcher_postimage(blob(repo, ctx["repaired"], DISPATCHER))}


def check_authored(ctx, authored, review, postimages):
    require(set(review) == {"added", "edited", "file_classes", "standalone_module_roles"},
            "Composition review field set differs")
    require(set(postimages) == EDITS, "Composition collision postimage census differs")
    added = {p: list(authored[p]) for p in sorted(authored.keys() - ctx["joined"].keys())}
    require(review["added"] == added and POLICY not in authored,
            "Composition added support inventory differs or already contains a seal")
    edited = {p: {"base": list(ctx["base"][p]), "repaired": list(ctx["repaired"][p]),
                  "research": list(ctx["research"][p]), "after": list(row(postimages[p]))}
              for p in sorted(EDITS)}
    require(review["edited"] == edited, "Composition collision review differs")
    expected = {**ctx["joined"], **{p: tuple(record) for p, record in added.items()},
                **{p: row(raw) for p, raw in postimages.items()}}
    require(authored == expected, "Composition changes a parent source or canonical product")
    require(all(authored[p][:2] == REGULAR for p in added), "Composition support mode differs")
    return edited


def policy_for(repo, authored_commit, review, ctx):
    from ..documentation_2026_11_26.archive_scope import tree
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Invalid authored merge identity")
    expected_parents(value(repo, "show", "-s", "--format=%P", authored_commit).split())
    authored = tree(repo, authored_commit)
    postimages = composition_postimages(repo, ctx, review)
    check_authored(ctx, authored, review, postimages)
    return authored, {"schema": SCHEMA, "base": BASE, "research": RESEARCH,
                      "research_tree": RESEARCH_TREE, "research_policy_sha256": RESEARCH_POLICY,
                      "repaired": REPAIRED_HEAD, "repaired_tree": REPAIRED_TREE,
                      "repaired_policy_sha256": REPAIRED_POLICY,
                      "authored": authored_commit,
                      "authored_tree": value(repo, "rev-parse", authored_commit + "^{tree}"),
                      "reviewed": review, "proof_acceptance": False,
                      "step4_proof_acceptance": False, "independent_approval": False,
                      "canonical_admission": False}


def check_sealed(authored, current, mutable, template, read, digest):
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)
            and digest != UNSEALED, "Unsealed research composition")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Sealed composition inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR, "Sealed composition mode differs")
    require(template.count(pin(UNSEALED)) == 1
            and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Sealed composition validator differs")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Sealed composition changed parent source or a protected canonical shard")
    return changed


def inspect(repo, head):
    from ..documentation_2026_11_26.archive_scope import tree
    from ..opica_composition.canonical import load_bytes
    ctx = context(repo)
    for ancestor in (RESEARCH, REPAIRED_HEAD):
        git(repo, "merge-base", "--is-ancestor", ancestor, head)
    current = tree(repo, head)
    require(SELF in current and POLICY in current and POLICY_SHA256 != UNSEALED,
            "Missing research composition seal")
    blob = ctx["repaired_scope"].blob
    raw = blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Composition policy digest differs")
    policy = load_bytes(raw)
    authored, expected = policy_for(repo, policy.get("authored"), policy.get("reviewed"), ctx)
    require(policy == expected, "Composition policy exact identity differs")
    git(repo, "merge-base", "--is-ancestor", policy["authored"], head)
    check_sealed(authored, current, ctx["mutable"], blob(repo, authored, SELF),
                 lambda p: blob(repo, current, p), POLICY_SHA256)
    report = ctx["report"]
    added = (set(report["delta"]["added"]) | (ctx["research"].keys() - ctx["base"].keys())
             | policy["reviewed"]["added"].keys() | {POLICY})
    edited = (set(report["delta"]["edited"]) | EDITS) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, composition_source_epoch=SCHEMA,
                  composition_repaired=REPAIRED_HEAD, composition_research=RESEARCH,
                  composition_authored=policy["authored"],
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in ctx["active"] if current[p] != ctx["legacy"][p])},
                  proof_acceptance=False, step4_proof_acceptance=False,
                  canonical_admission=False, independent_approval=False)
    return report


def main():
    from ..opica_composition.canonical import canonical_bytes, load_bytes
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("propose", "seal"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--authored")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.out.resolve()
    require(output != repo and repo not in output.parents and not output.exists(),
            "Composition output must be new and outside source")
    ctx, review = context(repo), load_bytes(args.reviewed.read_bytes())
    if args.mode == "propose":
        products = composition_postimages(repo, ctx, review)
    else:
        authored, policy = policy_for(repo, args.authored, review, ctx)
        template = ctx["repaired_scope"].blob(repo, authored, SELF)
        require(template.count(pin(UNSEALED)) == 1, "Authored composition template is already sealed")
        raw = canonical_bytes(policy) + b"\n"
        products = {POLICY: raw, SELF: template.replace(pin(UNSEALED), pin(sha256(raw).hexdigest()))}
    output.mkdir(parents=True)
    for path, raw in products.items():
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)


if __name__ == "__main__":
    main()

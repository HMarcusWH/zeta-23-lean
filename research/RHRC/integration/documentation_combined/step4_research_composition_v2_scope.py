"""Authenticate the third-pass PR333 repair and preserved PR340 composition.

The original research and V1 composition remain immutable historical epochs.
This successor joins the complete sealed V1 history with an exact, separately
sealed repaired predecessor. Only reviewed routing support changes, followed by
a seal-only commit and generated-only descendants, belong to this epoch.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from . import step4_research_composition_scope as predecessor
from . import step4_r3_scope as r3
from ..documentation_2026_11_26.archive_scope import tree
from ..opica_composition.canonical import canonical_bytes, load_bytes, require


BASE = "600018f35a5da7b1c6d51570ea089be75bc88ec0"
PREVIOUS = "da429f767bc4bad8d815f7aed2b85982ad15f237"
PREVIOUS_TREE = "a09669c0af2a4fb4330abc8a5c91be5dff06d094"
PREVIOUS_POLICY = "7a60a3275f61e05d31e39c06290c88cf417c151cedba36b29eaf84141d5d8f67"
RESEARCH = predecessor.RESEARCH
REPAIRED_HEAD = "0000000000000000000000000000000000000000"
REPAIRED_TREE = "0000000000000000000000000000000000000000"
REPAIRED_POLICY = "0000000000000000000000000000000000000000000000000000000000000000"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_research_composition_v2_scope.py"
TEST = PREFIX + "test_step4_research_composition_v2_scope.py"
POLICY = PREFIX + "STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json"
DISPATCHER = predecessor.DISPATCHER
GRAPH, SEMANTICS = predecessor.GRAPH, predecessor.SEMANTICS
COLLISIONS = frozenset({DISPATCHER, GRAPH, SEMANTICS})
QUALIFIER = "verification/step4-pr340/qualify_research.py"
ROUTER = "verification/step4-pr340/route_research.py"
RESEARCH_WORKFLOW = ".github/workflows/step4-pr340-research.yml"
SUPPORT_EDITS = frozenset({QUALIFIER, ROUTER, RESEARCH_WORKFLOW})
WORKFLOW_KEYS = ("integrated-qualification", "r2-composition", "paper", "shared",
                 "s3-direct", "alternate", "canonical", "orchestrate")
WORKFLOW_COPIES = frozenset(".github/workflows/step4-pr340-inherited-" + key + ".yml"
                          for key in WORKFLOW_KEYS)
POSTIMAGES = COLLISIONS | WORKFLOW_COPIES
REGULAR = predecessor.REGULAR
SCHEMA = "RHRC_STEP4_RESEARCH_COMPOSITION_V2"
UNSEALED = "0" * 64
POLICY_SHA256 = "0000000000000000000000000000000000000000000000000000000000000000"


git, value, row, pin = predecessor.git, predecessor.value, predecessor.row, predecessor.pin


def configured():
    for data, width in ((REPAIRED_HEAD, 40), (REPAIRED_TREE, 40), (REPAIRED_POLICY, 64)):
        require(isinstance(data, str) and re.fullmatch("[0-9a-f]{" + str(width) + "}", data)
                and data != "0" * width, "Unconfigured V2 repaired predecessor")
    require(REPAIRED_HEAD not in {BASE, PREVIOUS, RESEARCH},
            "V2 requires a new separately authenticated repaired predecessor")


def expected_parents(parents):
    require(parents == [PREVIOUS, REPAIRED_HEAD],
            "V2 authored merge must retain the complete prior composition first and exact repair second")


def source_union(base, repaired, previous):
    require(base.keys() <= repaired.keys() and base.keys() <= previous.keys(),
            "A composition parent deleted historical source")
    additions = previous.keys() - base.keys()
    require(not (additions & repaired.keys()), "Preserved research/support addition collides with repair")
    require({p for p in base if previous[p] != base[p]} == COLLISIONS,
            "Historical composition inherited-source delta differs")
    require(all(previous[p][:2] == REGULAR for p in additions),
            "Preserved research/support needs regular source blobs")
    return {**repaired, **{p: previous[p] for p in additions}}


def dispatcher_postimage(before):
    marker = f'    repair_v2_base = "{BASE}"\n'.encode("ascii")
    require(before.count(marker) == 1
            and b"from . import step4_research_composition" not in before,
            "V2 composition dispatcher predecessor differs")
    transition = f'''    composition_v2_previous = "{PREVIOUS}"
    composition_v2_repaired = "{REPAIRED_HEAD}"
    if composition_ancestor(composition_v2_previous) and composition_ancestor(composition_v2_repaired):
        from . import step4_research_composition_v2_scope
        return step4_research_composition_v2_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json" not in tree(repo, head),
            "Unreviewed V2 research composition marker")

    composed_research = "{predecessor.RESEARCH}"
    composed_repair = "{predecessor.REPAIRED_HEAD}"
    if composition_ancestor(composed_research) and composition_ancestor(composed_repair):
        from . import step4_research_composition_scope
        return step4_research_composition_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_RESEARCH_COMPOSITION_SCOPE.json" not in tree(repo, head),
            "Unreviewed research composition marker")

'''.encode("ascii")
    return before.replace(marker, transition + marker)


def encode(data):
    return json.dumps(data, ensure_ascii=False, indent=2).encode("utf-8") + b"\n"


def graph_union(base_raw, repaired_raw, previous_raw):
    base, repaired, previous = map(load_bytes, (base_raw, repaired_raw, previous_raw))
    require(all(encode(data) == raw for data, raw in
                ((base, base_raw), (repaired, repaired_raw), (previous, previous_raw))),
            "Composition graph parent serialization differs")
    fixed = {k: v for k, v in base.items() if k != "rules"}
    extras = []
    for parent in (previous, repaired):
        require({k: v for k, v in parent.items() if k != "rules"} == fixed,
                "A parent changed the graph classification vocabulary")
        count = len(parent["rules"]) - len(base["rules"])
        require(count >= 0 and parent["rules"][count:] == base["rules"],
                "A parent rewrote or reordered historical graph rules")
        extras.extend(parent["rules"][:count])
    ids = [rule["id"] for rule in extras + base["rules"]]
    require(len(ids) == len(set(ids)), "Composed parent graph rule collision")
    return {**base, "rules": extras + base["rules"]}


def semantics_union(base_raw, repaired_raw, previous_raw):
    base, repaired, previous = map(load_bytes, (base_raw, repaired_raw, previous_raw))
    require(all(encode(data) == raw for data, raw in
                ((base, base_raw), (repaired, repaired_raw), (previous, previous_raw))),
            "Composition semantic parent serialization differs")
    field = "standalone_module_roles"
    fixed = {k: v for k, v in base.items() if k != field}
    roles = dict(base[field])
    for parent in (previous, repaired):
        require({k: v for k, v in parent.items() if k != field} == fixed
                and base[field].keys() <= parent[field].keys()
                and all(parent[field][key] == value for key, value in base[field].items()),
                "A parent rewrote inherited semantic roles")
        added = {k: v for k, v in parent[field].items() if k not in base[field]}
        require(not (added.keys() & (roles.keys() | base["reachable_module_roles"].keys())),
                "Composed parent semantic role collision")
        roles.update(added)
    return {**base, field: roles}


def context(repo):
    configured()
    from . import step4_repair_scope_v2 as repaired_scope
    require(value(repo, "rev-parse", PREVIOUS + "^{tree}") == PREVIOUS_TREE
            and value(repo, "rev-parse", REPAIRED_HEAD + "^{tree}") == REPAIRED_TREE,
            "V2 composition parent tree differs")
    require(predecessor.POLICY_SHA256 == PREVIOUS_POLICY
            and repaired_scope.POLICY_SHA256 == REPAIRED_POLICY,
            "V2 parent policy implementation differs")
    prior = predecessor.inspect(repo, PREVIOUS)
    repaired_report = repaired_scope.inspect(repo, REPAIRED_HEAD)
    for report, head, identity in ((prior, PREVIOUS, PREVIOUS_POLICY),
                                    (repaired_report, REPAIRED_HEAD, REPAIRED_POLICY)):
        require(report["checked_commit"] == head and report["path_policy"] == identity
                and all(report.get(k) is False for k in (
                    "proof_acceptance", "step4_proof_acceptance", "canonical_admission", "independent_approval")),
                "V2 parent authentication or scientific disposition differs")
    require(prior["composition_research"] == RESEARCH
            and prior["composition_repaired"] == BASE
            and repaired_report.get("repair_source_epoch") == repaired_scope.SCHEMA,
            "V2 parent epoch differs")
    git(repo, "merge-base", "--is-ancestor", BASE, REPAIRED_HEAD)
    _, _, protected, active, mutable, valid_classes, legacy = repaired_scope.context(repo)
    old_context = predecessor.context(repo)
    require(active == old_context["active"] and mutable == old_context["mutable"]
            and len(active) == 77 and len(mutable) == 61,
            "V2 composition canonical boundary differs")
    base, repaired, previous = tree(repo, BASE), tree(repo, REPAIRED_HEAD), tree(repo, PREVIOUS)
    require(len(previous.keys() - base.keys()) == 295,
            "Preserved research and V1 support denominator differs")
    joined = source_union(base, repaired, previous)
    return {"report": repaired_report, "prior_report": prior, "base": base, "repaired": repaired,
            "previous": previous, "joined": joined, "protected": protected,
            "active": active, "mutable": mutable, "valid_classes": valid_classes,
            "legacy": legacy, "repaired_scope": repaired_scope}


def load_router(repo, ctx, review):
    import sys
    import types
    modules = {}
    for path in (QUALIFIER, ROUTER):
        record = tuple(review["edited"].get(path, {}).get("after", ctx["joined"][path]))
        require(record[:2] == REGULAR, "V2 routing implementation mode differs")
        # A proposal may not yet be a committed Git object. Once authored,
        # reconstruction always reads the reviewed object, not newer worktree
        # implementations. The fallback is authenticated against the same row.
        try:
            raw = git(repo, "cat-file", "blob", record[2])
        except subprocess.CalledProcessError:
            raw = (repo / path).read_bytes()
        require(row(raw) == record, "V2 routing implementation bytes differ")
        module = types.ModuleType(Path(path).stem)
        module.__file__ = str(repo / path)
        modules[path] = (module, raw)
    original = sys.modules.get("qualify_research")
    try:
        qualifier, raw = modules[QUALIFIER]
        exec(compile(raw, qualifier.__file__, "exec"), qualifier.__dict__)
        sys.modules["qualify_research"] = qualifier
        module, raw = modules[ROUTER]
        exec(compile(raw, module.__file__, "exec"), module.__dict__)
    finally:
        if original is None:
            sys.modules.pop("qualify_research", None)
        else:
            sys.modules["qualify_research"] = original
    require(tuple(module.KEYS) == WORKFLOW_KEYS, "V2 inherited workflow census differs")
    return module


def composition_postimages(repo, ctx, review):
    added, classes, roles = review["added"], review["file_classes"], review["standalone_module_roles"]
    require(SELF in added and TEST in added and POLICY not in added,
            "V2 composition requires new validator and tests before sealing")
    require(not (added.keys() & ctx["joined"].keys()), "V2 support replaces a parent path")
    require(all(tuple(record[:2]) == REGULAR for record in added.values()), "V2 support mode differs")
    r3.classification(review, added, ctx["valid_classes"])
    require(classes[SELF] == classes[TEST] == "RESEARCH_EXECUTABLE",
            "V2 composition implementation classification differs")
    blob = ctx["repaired_scope"].blob
    graph = graph_union(*(blob(repo, ctx[key], GRAPH) for key in ("base", "repaired", "previous")))
    semantics = semantics_union(*(blob(repo, ctx[key], SEMANTICS)
                                  for key in ("base", "repaired", "previous")))
    groups, ids = {}, {rule["id"] for rule in graph["rules"]}
    for path, kind in sorted({**classes, POLICY: "REGISTRY"}.items()):
        groups.setdefault(kind, []).append(path)
    rules = []
    for kind, paths in sorted(groups.items()):
        key = "step4_research_composition_v2_20261214_" + kind.lower()
        require(key not in ids, "V2 composition classification rule collides")
        rules.append({"file_class": kind, "id": key,
                      "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                      "trust_zone": "AUXILIARY_FORMALIZATION"
                      if kind in {"LEAN_ROOT", "LEAN_SOURCE"} else "AUDIT_ONLY"})
    graph["rules"] = rules + graph["rules"]
    require(not (roles.keys() & (semantics["standalone_module_roles"].keys()
                                | semantics["reachable_module_roles"].keys())),
            "V2 composition replaces an inherited semantic role")
    semantics["standalone_module_roles"].update(roles)
    products = {GRAPH: encode(graph), SEMANTICS: encode(semantics),
                DISPATCHER: dispatcher_postimage(blob(repo, ctx["repaired"], DISPATCHER))}
    route = load_router(repo, ctx, review)
    for key in WORKFLOW_KEYS:
        products[route.target_path(key)] = route.render(key, blob(repo, ctx["repaired"], route.source_path(key)))
    return products


def check_authored(ctx, authored, review, postimages):
    require(set(review) == {"added", "edited", "file_classes", "standalone_module_roles"},
            "V2 composition review field set differs")
    require(set(postimages) == POSTIMAGES, "V2 composition postimage census differs")
    require(ctx["joined"].keys() <= authored.keys(), "V2 composition deleted a preserved parent path")
    added = {p: list(authored[p]) for p in sorted(authored.keys() - ctx["joined"].keys())}
    require(review["added"] == added and POLICY not in authored,
            "V2 composition added support inventory differs or already contains a seal")
    changed = {p for p in ctx["joined"] if ctx["joined"][p] != authored[p]}
    require(COLLISIONS <= changed and changed <= POSTIMAGES | SUPPORT_EDITS,
            "V2 composition changes an unreviewable parent source or canonical product")
    edited = {p: {"before": list(ctx["joined"][p]), "after": list(authored[p])}
              for p in sorted(changed)}
    require(review["edited"] == edited, "V2 composition reviewed preimages or postimages differ")
    require(all(authored[p] == row(raw) for p, raw in postimages.items()),
            "V2 composition postimage is not its exact parent-union/routing derivation")
    require(all(authored[p][:2] == REGULAR for p in added.keys() | changed),
            "V2 composition support mode differs")
    return edited


def policy_for(repo, authored_commit, review, ctx):
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Invalid V2 authored merge identity")
    expected_parents(value(repo, "show", "-s", "--format=%P", authored_commit).split())
    authored = tree(repo, authored_commit)
    postimages = composition_postimages(repo, ctx, review)
    check_authored(ctx, authored, review, postimages)
    return authored, {"schema": SCHEMA, "base": BASE, "research": RESEARCH,
                      "previous": PREVIOUS, "previous_tree": PREVIOUS_TREE,
                      "previous_policy_sha256": PREVIOUS_POLICY,
                      "repaired": REPAIRED_HEAD, "repaired_tree": REPAIRED_TREE,
                      "repaired_policy_sha256": REPAIRED_POLICY,
                      "authored": authored_commit,
                      "authored_tree": value(repo, "rev-parse", authored_commit + "^{tree}"),
                      "reviewed": review, "proof_acceptance": False,
                      "step4_proof_acceptance": False, "independent_approval": False,
                      "canonical_admission": False}


def check_sealed(authored, current, mutable, template, read, digest):
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)
            and digest != UNSEALED, "Unsealed V2 research composition")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Sealed V2 composition inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR, "Sealed V2 composition mode differs")
    require(template.count(pin(UNSEALED)) == 1
            and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Sealed V2 composition validator differs")
    require(sha256(read(POLICY)).hexdigest() == digest, "Sealed V2 composition policy digest differs")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Sealed V2 composition changed parent source or a protected canonical shard")
    return changed


def check_lineage_steps(authored_commit, steps, mutable):
    require(steps, "V2 authored merge has no separate source seal")
    previous = authored_commit
    for index, (commit, parents, changed) in enumerate(steps):
        require(parents == [previous], "V2 seal/generated lineage is not a direct single-parent chain")
        if index == 0:
            require(set(changed) == {SELF, POLICY}, "V2 first successor must be a seal-only commit")
        else:
            require(set(changed) <= mutable,
                    "V2 post-seal history changed authored source or protected canonical shards")
        previous = commit
    return steps[0][0]


def sealed_lineage(repo, authored_commit, head, mutable):
    commits = value(repo, "rev-list", "--first-parent", "--reverse", authored_commit + ".." + head).split()
    steps = []
    previous = authored_commit
    for commit in commits:
        parents = value(repo, "show", "-s", "--format=%P", commit).split()
        changed = value(repo, "diff", "--no-renames", "--name-only", previous, commit).splitlines()
        steps.append((commit, parents, changed))
        previous = commit
    return check_lineage_steps(authored_commit, steps, mutable), commits


def check_history_snapshots(authored, snapshots, mutable, template, read, digest):
    require(snapshots, "V2 composition history has no source seal snapshot")
    for index, (commit, current) in enumerate(snapshots):
        check_sealed(authored, current, set() if index == 0 else mutable, template,
                     lambda path: read(commit, path), digest)


def inspect(repo, head):
    ctx = context(repo)
    for ancestor in (PREVIOUS, REPAIRED_HEAD):
        git(repo, "merge-base", "--is-ancestor", ancestor, head)
    current = tree(repo, head)
    require(SELF in current and POLICY in current and POLICY_SHA256 != UNSEALED,
            "Missing V2 research composition seal")
    blob = ctx["repaired_scope"].blob
    raw = blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "V2 composition policy digest differs")
    policy = load_bytes(raw)
    authored, expected = policy_for(repo, policy.get("authored"), policy.get("reviewed"), ctx)
    require(policy == expected, "V2 composition policy exact identity differs")
    git(repo, "merge-base", "--is-ancestor", policy["authored"], head)
    seal, commits = sealed_lineage(repo, policy["authored"], head, ctx["mutable"])
    template = blob(repo, authored, SELF)
    snapshots = [(commit, tree(repo, commit)) for commit in commits]
    history = dict(snapshots)
    check_history_snapshots(authored, snapshots, ctx["mutable"], template,
                            lambda commit, path: blob(repo, history[commit], path), POLICY_SHA256)
    report, prior = ctx["report"], ctx["prior_report"]
    added = (set(report["delta"]["added"]) | set(prior["delta"]["added"])
             | policy["reviewed"]["added"].keys() | {POLICY})
    edited = (set(report["delta"]["edited"]) | set(prior["delta"]["edited"])
              | policy["reviewed"]["edited"].keys()) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, composition_source_epoch=SCHEMA,
                  composition_repaired=REPAIRED_HEAD, composition_research=RESEARCH,
                  composition_predecessor=PREVIOUS,
                  composition_predecessor_path_policy=PREVIOUS_POLICY,
                  composition_authored=policy["authored"], composition_seal_commit=seal,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in ctx["active"] if current[p] != ctx["legacy"][p])},
                  proof_acceptance=False, step4_proof_acceptance=False,
                  canonical_admission=False, independent_approval=False)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("propose", "seal"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--authored")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.out.resolve()
    require(output != repo and repo not in output.parents and not output.exists(),
            "V2 composition output must be new and outside source")
    ctx, review = context(repo), load_bytes(args.reviewed.read_bytes())
    if args.mode == "propose":
        products = composition_postimages(repo, ctx, review)
    else:
        authored, policy = policy_for(repo, args.authored, review, ctx)
        template = ctx["repaired_scope"].blob(repo, authored, SELF)
        require(template.count(pin(UNSEALED)) == 1, "Authored V2 composition template is already sealed")
        raw = canonical_bytes(policy) + b"\n"
        products = {POLICY: raw, SELF: template.replace(pin(UNSEALED), pin(sha256(raw).hexdigest()))}
    output.mkdir(parents=True)
    for path, raw in products.items():
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)


if __name__ == "__main__":
    main()

"""Authenticate the third-pass qualification repair without rewriting prior seals.

The exact V1 head is the immutable predecessor. The reviewed authored commit
directly preserves it, a separate commit installs only this new seal and its
validator pin, and later commits may change only inherited mutable canonical
products. This source transition does not qualify a compiler run or admit a
mathematical claim.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from . import merge_all_scope as integrated
from . import step4_repair_scope as predecessor
from . import step4_r3_scope as round3
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import canonical_bytes, load_bytes, require


BASE = "600018f35a5da7b1c6d51570ea089be75bc88ec0"
BASE_TREE = "842f39f656d1b250e83ab79d06042f656d1e0e58"
BASE_POLICY = "3eb83cd20f2c27f59b83b908590c1e211d780295cb816a19c0b657e779e833a5"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_repair_scope_v2.py"
POLICY = PREFIX + "STEP4_REPAIR_V2_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
SCHEMA = "RHRC_STEP4_QUALIFICATION_REPAIR_SOURCE_V2"
UNSEALED = "0" * 64
POLICY_SHA256 = "2da578f81369de4bba1aefdb184aeedf61dace2fbed169c0f1da8132b29eee31"
REGULAR = ("100644", "blob")
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
COMPATIBILITY = "verification/step4-pr333/integration-20261209/analytic/compatibility/"


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def value(repo, *args):
    return predecessor.value(repo, *args)


def blob(repo, rows, path):
    return predecessor.blob(repo, rows, path)


def dispatcher_postimage(before):
    marker = b'    repair_base = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"\n'
    require(before.count(marker) == 1 and b"from . import step4_repair_scope_v2" not in before,
            "Repair V2 dispatcher predecessor differs")
    insertion = f'''    repair_v2_base = "{BASE}"
    if head != repair_v2_base and composition_ancestor(repair_v2_base):
        from . import step4_repair_scope_v2
        return step4_repair_scope_v2.inspect(repo, head)
    require(combined.PREFIX + "STEP4_REPAIR_V2_SCOPE.json" not in tree(repo, head),
            "Unreviewed qualification repair V2 marker")

'''.encode("ascii")
    return before.replace(marker, insertion + marker)


def historical_paths(before):
    """Keep every previous source authority and authenticated overlay immutable."""
    return {path for path in before if (
        (path.startswith(PREFIX) and path != DISPATCHER)
        or (path.startswith(COMPATIBILITY) and (
            path.endswith("-manifest.json") or "/evidence/" in path))
        or path in {"lean-toolchain", "lake-manifest.json", "AGENTS.md"}
    )}


def context(repo):
    report = predecessor.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == BASE_POLICY
            and report["repair_source_epoch"] == predecessor.SCHEMA
            and all(report[key] is False for key in (
                "proof_acceptance", "step4_proof_acceptance", "independent_approval", "canonical_admission")),
            "Repair V2 predecessor identity or scientific disposition differs")
    anchor, inherited, protected = round3.anchor_state(repo)
    legacy, active, shards, valid_classes = round3.canonical_context(repo, anchor)
    before = tree(repo, BASE)
    protected = set(protected) | historical_paths(before)
    mutable = active - shards - ((inherited["added"].keys() | inherited["edited"].keys()) & active)
    require(len(active) == 77 and len(shards) == 16 and mutable <= active - shards,
            "Repair V2 canonical boundary differs")
    return report, before, protected, active, mutable, valid_classes, legacy


def graph_postimages(before_classes, before_semantics, classes, roles):
    file_classes, semantics = load_bytes(before_classes), load_bytes(before_semantics)

    def encode(data):
        return json.dumps(data, ensure_ascii=False, indent=2).encode("utf-8") + b"\n"

    require(encode(file_classes) == before_classes and encode(semantics) == before_semantics,
            "Repair graph predecessor serialization differs")
    groups = {}
    for path, kind in sorted({**classes, POLICY: "REGISTRY"}.items()):
        groups.setdefault(kind, []).append(path)
    ids = {rule["id"] for rule in file_classes["rules"]}
    rules = []
    for kind, paths in sorted(groups.items()):
        rule_id = "step4_qualification_repair_v2_20261214_" + kind.lower()
        require(rule_id not in ids, "Repair classification rule collision")
        rules.append({"file_class": kind, "id": rule_id,
                      "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                      "trust_zone": "AUXILIARY_FORMALIZATION" if kind in {"LEAN_ROOT", "LEAN_SOURCE"}
                                    else "AUDIT_ONLY"})
    file_classes["rules"] = rules + file_classes["rules"]
    existing = semantics["standalone_module_roles"].keys() | semantics["reachable_module_roles"].keys()
    require(not (existing & roles.keys()), "Repair attempted to replace an inherited semantic role")
    semantics["standalone_module_roles"].update(roles)
    return {integrated.CLASSES: encode(file_classes), integrated.SEMANTICS: encode(semantics)}


def review_delta(before, authored, protected, active, review, valid_classes):
    require(before.keys() <= authored.keys(), "Repair deleted historical source")
    added = {p: list(authored[p]) for p in sorted(authored.keys() - before.keys())}
    edited = {p: {"before": list(before[p]), "after": list(authored[p])}
              for p in sorted(before) if before[p] != authored[p]}
    require(isinstance(review, dict)
            and set(review) == {"added", "edited", "file_classes", "standalone_module_roles"}
            and review["added"] == added and review["edited"] == edited,
            "Repair exact reviewed path/blob inventory differs")
    names = added.keys() | edited.keys()
    require(SELF in added and DISPATCHER in edited and POLICY not in authored,
            "Repair requires an authored validator and dispatcher before sealing")
    require(not (names & protected) and not (names & active),
            "Repair touched a frozen fixture, contract, validator or canonical product")
    require(all(authored[path][:2] == REGULAR for path in names), "Repair changed a source mode or type")
    classes, roles = round3.classification(review, added, valid_classes)
    return {"added": added, "edited": edited, "file_classes": classes, "standalone_module_roles": roles}


def policy_for(repo, authored_commit, review, before, protected, active, valid_classes):
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Repair authored commit is invalid")
    require(value(repo, "show", "-s", "--format=%P", authored_commit) == BASE,
            "Repair authored commit must directly preserve the reviewed predecessor")
    authored = tree(repo, authored_commit)
    reviewed = review_delta(before, authored, protected, active, review, valid_classes)
    require(blob(repo, authored, DISPATCHER) == dispatcher_postimage(blob(repo, before, DISPATCHER)),
            "Repair dispatcher is not the exact authenticated transition")
    for path, expected in graph_postimages(blob(repo, before, integrated.CLASSES),
            blob(repo, before, integrated.SEMANTICS), reviewed["file_classes"],
            reviewed["standalone_module_roles"]).items():
        require(blob(repo, authored, path) == expected, "Repair graph postimage differs: " + path)
    return authored, {"schema": SCHEMA, "base": BASE, "base_tree": BASE_TREE,
                      "base_policy_sha256": BASE_POLICY, "authored": authored_commit,
                      "authored_tree": value(repo, "rev-parse", authored_commit + "^{tree}"),
                      "transition": {"seal": "POLICY_AND_VALIDATOR_PIN_ONLY",
                                     "successors": "MUTABLE_CANONICAL_PRODUCTS_ONLY"},
                      "reviewed": reviewed, "proof_acceptance": False,
                      "canonical_admission": False, "independent_approval": False}


def check_sealed(authored, current, mutable, template, read, digest):
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest) and digest != UNSEALED,
            "Unsealed qualification repair")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Sealed repair inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR,
            "Sealed repair mode or object type differs")
    require(sha256(read(POLICY)).hexdigest() == digest, "Sealed repair policy digest differs")
    require(template.count(pin(UNSEALED)) == 1
            and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Sealed repair validator differs from its authored template")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Sealed repair changed authored source or a protected canonical shard")
    return changed


def commit_sequence(authored_commit, head, records):
    """Require one seal, then a linear generated-only continuation."""
    commits = []
    previous = authored_commit
    for fields in records:
        require(isinstance(fields, list) and len(fields) == 2
                and re.fullmatch(r"[0-9a-f]{40}", fields[0])
                and fields[1] == previous and fields[0] not in commits,
                "Repair V2 seal and generated successors must each have their exact single parent")
        commits.append(fields[0])
        previous = fields[0]
    require(commits and previous == head, "Repair V2 has no exact authored-to-sealed continuation")
    return commits


def check_lineage(repo, authored_commit, head, authored, mutable, template, digest):
    records = [line.split() for line in value(
        repo, "rev-list", "--ancestry-path", "--reverse", "--topo-order", "--parents",
        authored_commit + ".." + head).splitlines()]
    commits = commit_sequence(authored_commit, head, records)
    for index, commit in enumerate(commits):
        current = tree(repo, commit)
        changed = check_sealed(authored, current, mutable if index else set(), template,
                               lambda path: blob(repo, current, path), digest)
        if index == 0:
            require(not changed and current[SELF] != authored[SELF],
                    "Repair V2 first successor must install only its seal and validator pin")
    return commits[0], commits[1:]


def inspect(repo, head):
    git(repo, "merge-base", "--is-ancestor", BASE, head)
    require(head != BASE, "Expected a qualification repair successor")
    report, before, protected, active, mutable, valid_classes, legacy = context(repo)
    current = tree(repo, head)
    require(POLICY in current and SELF in current and POLICY_SHA256 != UNSEALED,
            "Missing qualification repair seal")
    raw = blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Qualification repair policy digest differs")
    policy = load_bytes(raw)
    authored, expected = policy_for(repo, policy.get("authored"), policy.get("reviewed"),
                                    before, protected, active, valid_classes)
    require(policy == expected, "Qualification repair policy identity differs")
    git(repo, "merge-base", "--is-ancestor", policy["authored"], head)
    seal_commit, successors = check_lineage(repo, policy["authored"], head, authored, mutable,
                                            blob(repo, authored, SELF), POLICY_SHA256)
    added = set(report["delta"]["added"]) | policy["reviewed"]["added"].keys() | {POLICY}
    edited = (set(report["delta"]["edited"]) | policy["reviewed"]["edited"].keys()) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, repair_source_epoch=SCHEMA, repair_predecessor=BASE,
                  repair_predecessor_path_policy=BASE_POLICY, repair_authored=policy["authored"],
                  repair_seal_commit=seal_commit, repair_generated_successors=successors,
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if current[p] != legacy[p])},
                  proof_acceptance=False, step4_proof_acceptance=False,
                  independent_approval=False, canonical_admission=False)
    return report


def seal(repo, authored_commit, reviewed_path, output):
    repo, output = repo.resolve(), output.resolve()
    require(output != repo and repo not in output.parents, "Repair seal output belongs outside source")
    _, before, protected, active, _, valid_classes, _ = context(repo)
    authored, policy = policy_for(repo, authored_commit, load_bytes(reviewed_path.read_bytes()),
                                  before, protected, active, valid_classes)
    template = blob(repo, authored, SELF)
    require(template.count(pin(UNSEALED)) == 1, "Repair authored validator is not an unsealed template")
    raw = canonical_bytes(policy) + b"\n"
    digest = sha256(raw).hexdigest()
    output.mkdir(parents=True, exist_ok=False)
    (output / Path(POLICY).name).write_bytes(raw)
    (output / Path(SELF).name).write_bytes(template.replace(pin(UNSEALED), pin(digest)))
    print(digest)


def propose_graph(repo, reviewed_path, output):
    repo, output = repo.resolve(), output.resolve()
    require(output != repo and repo not in output.parents, "Repair graph output belongs outside source")
    _, before, _, _, _, valid_classes, _ = context(repo)
    review = load_bytes(reviewed_path.read_bytes())
    classes, roles = round3.classification(review, review["added"], valid_classes)
    require(not (classes.keys() & before.keys()) and POLICY not in classes,
            "Repair graph additions overlap inherited source or the new policy")
    images = graph_postimages(blob(repo, before, integrated.CLASSES),
                              blob(repo, before, integrated.SEMANTICS), classes, roles)
    output.mkdir(parents=True, exist_ok=False)
    for path, raw in images.items():
        (output / Path(path).name).write_bytes(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--authored")
    parser.add_argument("--reviewed", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--propose-graph", action="store_true")
    args = parser.parse_args()
    if args.propose_graph:
        require(args.authored is None, "Graph proposal does not authenticate an authored commit")
        propose_graph(args.repo, args.reviewed, args.out)
        return
    require(args.authored is not None, "The exact authored commit is required for sealing")
    seal(args.repo, args.authored, args.reviewed, args.out)


if __name__ == "__main__":
    main()

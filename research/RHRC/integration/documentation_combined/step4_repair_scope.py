"""Authenticate the reviewed December qualification repairs and their source seal.

The original Round 3 validator and its policy remain immutable. A repair is a
new exact source transition from the reviewed PR333 head, followed by a seal.
Only the existing mutable canonical products may change after that seal.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from . import merge_all_scope as integrated
from . import step4_r3_scope as predecessor
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import canonical_bytes, load_bytes, require


BASE = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
BASE_TREE = "dcc6826a53ded515ac119e8e3b0c81c348c8fb75"
BASE_POLICY = "6f7c4556e7ed29c9c3b2cea426723fbbbff242bd049a66e62b08915f5a5cf058"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_repair_scope.py"
POLICY = PREFIX + "STEP4_REPAIR_SCOPE.json"
DISPATCHER = PREFIX + "merge_all_scope.py"
SCHEMA = "RHRC_STEP4_QUALIFICATION_REPAIR_SOURCE_V1"
UNSEALED = "0" * 64
POLICY_SHA256 = "d4f98aaf6dd6404148079589940dec3ece10a1b213990a31e5f49cd20ffc061a"
REGULAR = ("100644", "blob")
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def value(repo, *args):
    return predecessor.value(repo, *args)


def blob(repo, rows, path):
    return predecessor.blob(repo, rows, path)


def dispatcher_postimage(before):
    marker = b'    r3_anchor = "fcb5e2c969438028371679b9f441eeba872383f3"\n'
    require(before.count(marker) == 1 and b"from . import step4_repair_scope" not in before,
            "Repair dispatcher predecessor differs")
    insertion = f'''    repair_base = "{BASE}"
    if head != repair_base and composition_ancestor(repair_base):
        from . import step4_repair_scope
        return step4_repair_scope.inspect(repo, head)
    require(combined.PREFIX + "STEP4_REPAIR_SCOPE.json" not in tree(repo, head),
            "Unreviewed qualification repair marker")

'''.encode("ascii")
    return before.replace(marker, insertion + marker)


def context(repo):
    report = predecessor.inspect(repo, BASE)
    require(report["checked_commit"] == BASE and report["checked_tree"] == BASE_TREE
            and report["path_policy"] == BASE_POLICY
            and all(report[key] is False for key in (
                "proof_acceptance", "step4_proof_acceptance", "independent_approval", "canonical_admission")),
            "Repair predecessor identity or scientific disposition differs")
    anchor, inherited, protected = predecessor.anchor_state(repo)
    legacy, active, shards, valid_classes = predecessor.canonical_context(repo, anchor)
    protected = set(protected) | {predecessor.SELF, predecessor.POLICY}
    mutable = active - shards - ((inherited["added"].keys() | inherited["edited"].keys()) & active)
    require(len(active) == 77 and len(shards) == 16, "Repair canonical boundary differs")
    return report, tree(repo, BASE), protected, active, mutable, valid_classes, legacy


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
        rule_id = "step4_qualification_repair_20261214_" + kind.lower()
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
    require(set(review) == {"added", "edited", "file_classes", "standalone_module_roles"}
            and review["added"] == added and review["edited"] == edited,
            "Repair exact reviewed path/blob inventory differs")
    names = added.keys() | edited.keys()
    require(SELF in added and DISPATCHER in edited and POLICY not in authored,
            "Repair requires an authored validator and dispatcher before sealing")
    require(not (names & protected) and not (names & active),
            "Repair touched a frozen fixture, contract, validator or canonical product")
    require(all(authored[path][:2] == REGULAR for path in names), "Repair changed a source mode or type")
    classes, roles = predecessor.classification(review, added, valid_classes)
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
                      "reviewed": reviewed, "proof_acceptance": False,
                      "canonical_admission": False, "independent_approval": False}


def check_sealed(authored, current, mutable, template, read, digest):
    require(re.fullmatch(r"[0-9a-f]{64}", digest) and digest != UNSEALED,
            "Unsealed qualification repair")
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Sealed repair inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR,
            "Sealed repair mode or object type differs")
    require(template.count(pin(UNSEALED)) == 1
            and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Sealed repair validator differs from its authored template")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Sealed repair changed authored source or a protected canonical shard")
    return changed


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
    check_sealed(authored, current, mutable, blob(repo, authored, SELF),
                 lambda path: blob(repo, current, path), POLICY_SHA256)
    added = set(report["delta"]["added"]) | policy["reviewed"]["added"].keys() | {POLICY}
    edited = (set(report["delta"]["edited"]) | policy["reviewed"]["edited"].keys()) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=POLICY_SHA256, repair_source_epoch=SCHEMA, repair_predecessor=BASE,
                  repair_predecessor_path_policy=BASE_POLICY, repair_authored=policy["authored"],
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--authored", required=True)
    parser.add_argument("--reviewed", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    seal(args.repo, args.authored, args.reviewed, args.out)


if __name__ == "__main__":
    main()

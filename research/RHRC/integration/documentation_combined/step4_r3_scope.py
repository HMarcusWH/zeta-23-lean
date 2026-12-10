"""Verify the committed Round 3 anchor and a separately reviewed additive successor."""

import argparse
from hashlib import sha256
import json
import re
from pathlib import Path

from . import merge_all_scope as integrated
from . import source_scope as combined
from . import step4_publication_scope as predecessor_scope
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import canonical_bytes, load_bytes, require


ANCHOR = "fcb5e2c969438028371679b9f441eeba872383f3"
ANCHOR_TREE = "73903c6d38c0bdeadc2e69a5542a7f80a1a3a77e"
ANCHOR_SEAL = "199702cea4c1b60abcd02803acef00e6449556960c22aaa7c5e0505f83c754f2"
PREDECESSOR = "3dc7023b9ba36c191204914470ff7b6e2a8484ba"
PREDECESSOR_TREE = "c202f2b899d2bdff8096aa8169a6f816583a35b8"
R2_ANCHOR = "9f62bf89b4e86adcdfea155c2322859bed000bdd"
PUBLICATION = "f6471f0e2027e2aaaca1315e0768826ee01e5840"
PREFIX = "research/RHRC/integration/documentation_combined/"
SELF = PREFIX + "step4_r3_scope.py"
DISPATCHER = PREFIX + "merge_all_scope.py"
POLICY = PREFIX + "STEP4_R3_SUCCESSOR_SCOPE.json"
SCHEMA = "RHRC_STEP4_ROUND3_REVIEWED_SUCCESSOR_V1"
UNSEALED = "0" * 64
POLICY_SHA256 = "ae32a0f15e4ae6f55a0a2dba948cdd0e20e09b25dd430d21b3506873c001f232"
REGULAR = ("100644", "blob")
ROLE = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
R2_INPUTS = "verification/step4-pr333/r2-integration-20261210/INPUTS.json"
R2_CATALOG = "verification/step4-pr333/r2-integration-20261210/SUPPLEMENTAL_ROOTS.json"
R3_CATALOG = "verification/step4-pr333/r3-integration-20261210/SUPPLEMENTAL_ROOTS.json"


def pin(digest):
    return f'POLICY_SHA256 = "{digest}"\n'.encode("ascii")


def value(repo, *args):
    return combined.value(repo, *args)


def blob(repo, rows, path):
    require(rows[path][:2] == REGULAR, f"source object type differs: {path}")
    return git(repo, "cat-file", "blob", rows[path][2])


def delta(before, after):
    require(before.keys() <= after.keys(), "Round 3 successor removed a tracked path")
    return {
        "added": {p: list(after[p]) for p in sorted(after.keys() - before.keys())},
        "edited": {p: list(after[p]) for p in sorted(before) if before[p] != after[p]},
    }


def anchor_state(repo):
    for commit, identity in ((ANCHOR, ANCHOR_TREE), (PREDECESSOR, PREDECESSOR_TREE)):
        require(value(repo, "rev-parse", commit + "^{tree}") == identity,
                f"Round 3 inherited source identity differs: {commit}")
    parents = value(repo, "show", "-s", "--format=%P", ANCHOR).split()
    require(len(parents) == len(set(parents)) == 17 and parents[0] == PREDECESSOR,
            "Round 3 original 16 donor parents differ")
    for ancestor in [R2_ANCHOR, PUBLICATION, *parents[1:]]:
        git(repo, "merge-base", "--is-ancestor", ancestor, ANCHOR)
    before, anchor = tree(repo, PREDECESSOR), tree(repo, ANCHOR)
    inherited = delta(before, anchor)
    require(len(inherited["added"]) == 167 and len(inherited["edited"]) == 4,
            "Round 3 committed path denominator differs")
    r2 = load_bytes(blob(repo, anchor, R2_INPUTS))
    require(len(r2["frozen_expected_blobs"]) == 136 and len(r2["frozen_registry_blobs"]) == 5,
            "Round 3 inherited frozen denominator differs")
    frozen = set(r2["frozen_expected_blobs"]) | set(r2["frozen_registry_blobs"])
    for path, want in ((R2_CATALOG, 19), (R3_CATALOG, 37)):
        catalog = load_bytes(blob(repo, anchor, path))
        require(len(catalog["fixtures"]) == want, f"Round 3 inherited fixture catalog differs: {path}")
        frozen |= {entry["path"] for group in ("fixtures", "comparators") for entry in catalog[group]}
    protected = frozen | {
        R2_INPUTS, R2_CATALOG, R3_CATALOG, predecessor_scope.POLICY, predecessor_scope.SELF,
        PREFIX + "STEP4_SUCCESSOR_SCOPE.json", PREFIX + "step4_scope.py",
        "verification/step4-pr333/integration-20261209/check_integration.py",
        "verification/step4-pr333/r2-integration-20261210/check_composition.py",
    }
    protected |= {p for p in inherited["added"] if "/gamma-provenance/snapshots/" in p}
    return anchor, inherited, protected


def classification(review, added, valid_classes):
    classes = review["file_classes"]
    roles = review["standalone_module_roles"]
    require(isinstance(classes, dict) and classes.keys() == added.keys()
            and all(kind in valid_classes for kind in classes.values()),
            "Round 3 added source classification differs from the finite reviewed paths")
    modules = {path.removeprefix("comparator/").removesuffix(".lean").replace("/", ".")
               for path, kind in classes.items() if kind in {"LEAN_ROOT", "LEAN_SOURCE"}}
    require(isinstance(roles, dict) and roles.keys() == modules and all(role == ROLE for role in roles.values()),
            "Round 3 new proof modules must have reviewed standalone candidate roles")
    return classes, roles


def reviewed_source(anchor, authored, protected, active, review, valid_classes):
    changes = delta(anchor, authored)
    require(SELF in changes["added"] and DISPATCHER in changes["edited"] and POLICY not in authored,
            "A successor needs the new validator and dispatcher and precedes its seal")
    require(set(review) == {"added", "edited", "file_classes", "standalone_module_roles"},
            "Round 3 reviewed source format differs")
    edits = {path: {"before": list(anchor[path]), "after": after}
             for path, after in changes["edited"].items()}
    require(review["added"] == changes["added"] and review["edited"] == edits,
            "Round 3 reviewed exact path/blob inventory differs")
    names = changes["added"].keys() | changes["edited"].keys()
    require(not (names & protected) and not (names & active),
            "Round 3 successor touched original fixtures, protected contracts or canonical products")
    require(all(authored[path][:2] == REGULAR for path in names), "Round 3 successor mode differs")
    classes, roles = classification(review, changes["added"], valid_classes)
    return {"added": changes["added"], "edited": edits, "file_classes": classes, "standalone_module_roles": roles}


def graph_postimages(repo, anchor, classes, roles):
    class_raw = blob(repo, anchor, integrated.CLASSES)
    role_raw = blob(repo, anchor, integrated.SEMANTICS)
    file_classes, semantics = load_bytes(class_raw), load_bytes(role_raw)

    def format_graph(value):
        return json.dumps(value, ensure_ascii=False, indent=2).encode() + b"\n"

    require(format_graph(file_classes) == class_raw and format_graph(semantics) == role_raw,
            "Round 3 inherited graph formatting differs")
    by_class = {}
    for path, kind in sorted({**classes, POLICY: "REGISTRY"}.items()):
        by_class.setdefault(kind, []).append(path)
    ids = {row["id"] for row in file_classes["rules"]}
    new_rules = []
    for kind, paths in sorted(by_class.items()):
        rule_id = "step4_r3_successor_" + kind.lower()
        require(rule_id not in ids, f"Round 3 successor graph rule collides: {rule_id}")
        trust = "AUXILIARY_FORMALIZATION" if kind in {"LEAN_ROOT", "LEAN_SOURCE"} else "AUDIT_ONLY"
        new_rules.append({"file_class": kind, "id": rule_id,
                          "pattern": r"\A(?:" + "|".join(map(re.escape, paths)) + r")\Z",
                          "trust_zone": trust})
    file_classes["rules"] = new_rules + file_classes["rules"]
    old_roles = semantics["standalone_module_roles"].keys() | semantics["reachable_module_roles"].keys()
    require(not (old_roles & roles.keys()), "Round 3 graph would replace an inherited semantic role")
    semantics["standalone_module_roles"].update(roles)
    return {integrated.CLASSES: format_graph(file_classes), integrated.SEMANTICS: format_graph(semantics)}


def policy_for(repo, authored_commit, review, anchor, protected, active, valid_classes):
    require(isinstance(authored_commit, str) and re.fullmatch(r"[0-9a-f]{40}", authored_commit),
            "Round 3 reviewed authored commit is invalid")
    parents = value(repo, "show", "-s", "--format=%P", authored_commit).split()
    require(parents and parents[0] == ANCHOR, "Round 3 authored successor first parent differs")
    authored = tree(repo, authored_commit)
    data = reviewed_source(anchor, authored, protected, active, review, valid_classes)
    for path, want in graph_postimages(repo, anchor, data["file_classes"], data["standalone_module_roles"]).items():
        require(blob(repo, authored, path) == want, f"Round 3 reviewed graph postimage differs: {path}")
    return authored, {
        "schema": SCHEMA, "anchor": ANCHOR, "anchor_tree": ANCHOR_TREE, "anchor_seal_sha256": ANCHOR_SEAL,
        "authored": authored_commit, "authored_tree": value(repo, "rev-parse", authored_commit + "^{tree}"),
        "reviewed": data,
    }


def classify_sealed(authored, current, active, protected, read, template, digest):
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Round 3 sealed tree does not match the reviewed authored inventory")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR and protected <= active,
            "Round 3 sealed mode or protected canonical product inventory differs")
    require(template.count(pin(UNSEALED)) == 1 and read(SELF) == template.replace(pin(UNSEALED), pin(digest)),
            "Round 3 sealed validator differs from the reviewed unsealed template")
    changed = {path for path in authored if path != SELF and authored[path] != current[path]}
    require(changed <= active - protected and all(current[path][:2] == REGULAR for path in changed),
            "Round 3 sealed tree changed reviewed source or a protected canonical product")
    return changed


def canonical_context(repo, anchor):
    legacy, active, _ = integrated.baseline(repo)
    protected = integrated.REGISTERED_SHARDS
    require(len(active) == 77 and len(protected) == 16 and protected <= active,
            "Round 3 inherited canonical product inventory differs")
    classes = load_bytes(blob(repo, anchor, integrated.CLASSES))
    return legacy, active, protected, set(classes["classes"]) - {classes["unknown_class"]}


def historical_report(repo):
    # Execute the existing publication validator on its actual prior checkout.
    # It independently authenticates the exact arithmetic and main parents.
    report = predecessor_scope.inspect(repo, PREDECESSOR)
    require(report["checked_commit"] == PREDECESSOR and report["checked_tree"] == PREDECESSOR_TREE
            and report["proof_acceptance"] is False, "Round 3 predecessor source or authority differs")
    return report


def inspect(repo, head):
    git(repo, "merge-base", "--is-ancestor", ANCHOR, head)
    anchor, inherited, protected_source = anchor_state(repo)
    report = historical_report(repo)
    legacy, active, protected_generated, valid_classes = canonical_context(repo, anchor)
    current = tree(repo, head)
    source_added, source_edited = set(inherited["added"]), set(inherited["edited"])
    policy_digest = ANCHOR_SEAL
    if head != ANCHOR:
        require(POLICY in current and SELF in current and POLICY_SHA256 != UNSEALED,
                "Missing reviewed Round 3 successor seal")
        raw = blob(repo, current, POLICY)
        require(sha256(raw).hexdigest() == POLICY_SHA256, "Round 3 successor policy bytes differ")
        policy = load_bytes(raw)
        authored_commit = policy.get("authored")
        authored, expected = policy_for(repo, authored_commit, policy["reviewed"], anchor, protected_source,
                                        active, valid_classes)
        require(policy == expected, "Round 3 successor policy exact identity differs")
        git(repo, "merge-base", "--is-ancestor", authored_commit, head)
        review = policy["reviewed"]
        anchored_paths = protected_source | inherited["added"].keys() | inherited["edited"].keys()
        classify_sealed(authored, current, active, protected_generated | (anchored_paths & active),
                        lambda path: blob(repo, current, path), blob(repo, authored, SELF), POLICY_SHA256)
        source_added |= set(review["added"]) | {POLICY}
        source_edited |= set(review["edited"])
        policy_digest = POLICY_SHA256
    added = set(report["delta"]["added"]) | source_added
    edited = (set(report["delta"]["edited"]) | source_edited) - added
    report.update(checked_commit=head, checked_tree=value(repo, "rev-parse", head + "^{tree}"),
                  path_policy=policy_digest, round3_source_epoch=SCHEMA, round3_anchor=ANCHOR,
                  round3_anchor_seal_sha256=ANCHOR_SEAL, round3_original_paths=171,
                  round3_predecessor_path_policy=report["path_policy"],
                  generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                  delta={"added": sorted(added), "edited": sorted(edited), "deleted": [],
                         "generated": sorted(p for p in active if current[p] != legacy[p])},
                  proof_acceptance=False, step4_proof_acceptance=False, independent_approval=False,
                  canonical_admission=False)
    return report


def seal(repo, authored_commit, reviewed, output):
    repo, output = repo.resolve(), output.resolve()
    require(output != repo and repo not in output.parents, "Round 3 seal output belongs outside the checkout")
    anchor, _, protected = anchor_state(repo)
    historical_report(repo)
    _, active, _, valid_classes = canonical_context(repo, anchor)
    authored, policy = policy_for(repo, authored_commit, load_bytes(reviewed.read_bytes()), anchor,
                                  protected, active, valid_classes)
    template = blob(repo, authored, SELF)
    require(template.count(pin(UNSEALED)) == 1, "Round 3 authored validator is not an unsealed template")
    raw = canonical_bytes(policy) + b"\n"
    digest = sha256(raw).hexdigest()
    output.mkdir(parents=True, exist_ok=False)
    (output / Path(POLICY).name).write_bytes(raw)
    (output / Path(SELF).name).write_bytes(template.replace(pin(UNSEALED), pin(digest)))
    print(digest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--authored")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--propose-graph", action="store_true")
    args = parser.parse_args()
    if args.propose_graph:
        repo, output = args.repo.resolve(), args.out.resolve()
        require(output != repo and repo not in output.parents, "Round 3 proposed graph belongs outside the checkout")
        anchor, _, _ = anchor_state(repo)
        review = load_bytes(args.reviewed.read_bytes())
        known = load_bytes(blob(repo, anchor, integrated.CLASSES))
        valid = set(known["classes"]) - {known["unknown_class"]}
        classes, roles = classification(review, review["added"], valid)
        require(not (classes.keys() & anchor.keys()) and POLICY not in classes,
                "Proposed graph additions overlap current source or the policy")
        images = graph_postimages(repo, anchor, classes, roles)
        output.mkdir(parents=True, exist_ok=False)
        for path, raw in images.items():
            (output / Path(path).name).write_bytes(raw)
        return
    seal(args.repo, args.authored, args.reviewed, args.out)


if __name__ == "__main__":
    main()

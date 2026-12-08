"""Exact dual-parent publication/Step 4 composition; source admission only.

Neither historical parent gate is weakened. A new Step 4 seal or main head
requires a new reviewed composition. Canonical products are not admitted here.
"""
from hashlib import sha256
import re

from . import merge_all_scope as integrated
from . import source_scope as combined
from . import step4_scope
from . import december_publication_scope as publication_scope
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "a8f2c5930e79a26657fffeabb6833f68ba0d917b"
BASE_TREE = "9d20fb60fd48d0645dce3ba6ea985081c782ae8e"
STEP = "d4dc027b50a32fba527ff8d388bca89efc9b28ba"
STEP_TREE = "81cee6fc55bc646b6be7cd4848a355ce933092cf"
PUBLICATION = "f6471f0e2027e2aaaca1315e0768826ee01e5840"
PUBLICATION_TREE = "89aef9e06243f00bd8c904f26c28a6906a3539d9"
SELF = "research/RHRC/integration/documentation_combined/step4_publication_scope.py"
POLICY = "research/RHRC/integration/documentation_combined/STEP4_PUBLICATION_SCOPE.json"
SCHEMA = "RHRC_STEP4_PUBLICATION_COMPOSITION_V1"
POLICY_SHA256 = "0000000000000000000000000000000000000000000000000000000000000000"
REGULAR = ("100644", "blob")
CONFLICTS = {"research/RHRC/graph/FILE_CLASSES.json", "research/RHRC/integration/documentation_combined/merge_all_scope.py"}
# Unmodified historical research note from add0b3ba7f7ce403087a9acc635128abfe8cbfcd.
EXTERNAL_CLAIMS_AUDIT = ("research/RHRC/integration/opica_round6/evidence/"
                         "step4-external-claims-2026-11-20/EXTERNAL_CLAIMS_STEP4_AUDIT.md")
EXTERNAL_CLAIMS_BLOB = "49356abaffc4c11fcb44818e153be3621dd4b126"
ADDED = {
    SELF, "research/RHRC/integration/documentation_combined/test_step4_publication_scope.py",
    ".github/workflows/step4-publication-source-review.yml", EXTERNAL_CLAIMS_AUDIT,
}


def merge_parent_trees(base, step, publication, resolutions, immutable):
    require(base.keys() <= step.keys() and base.keys() <= publication.keys(),
            "Composed parent removed a historical path")
    require(immutable <= base.keys() and all(base[p] == step[p] == publication[p] for p in immutable),
            "Composed parent changed protected product bytes")
    result, conflicts = {}, set()
    for path in step.keys() | publication.keys():
        old, left, right = base.get(path), step.get(path), publication.get(path)
        if left == right or right == old:
            row = left
        elif left == old:
            row = right
        else:
            conflicts.add(path)
            require(path in resolutions and old is not None, "Unreviewed parent conflict: " + path)
            require(old[:2] == left[:2] == right[:2] == REGULAR,
                    "Parent conflict object mode differs: " + path)
            row = resolutions[path]
            require(row[:2] == REGULAR and row != left and row != right,
                    "Parent conflict not independently composed: " + path)
        require(row is not None, "Composition deleted a path: " + path)
        if row != old:
            require(row[:2] == REGULAR and re.fullmatch(r"[0-9a-f]{40}", row[2]) is not None,
                    "Unexpected changed source object: " + path)
        result[path] = row
    require(conflicts == set(resolutions), "Exact conflict denominator differs")
    return result


def seal_continuation(authored, current, active, protected, template, validator, digest):
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Composed successor path inventory differs")
    require(current[SELF][:2] == current[POLICY][:2] == REGULAR and protected <= active,
            "Composed seal mode or protected product inventory differs")
    zero = ('POLICY_SHA256 = "' + "0"*64 + '"\n').encode("ascii")
    pin = ('POLICY_SHA256 = "' + digest + '"\n').encode("ascii")
    require(re.fullmatch(r"[0-9a-f]{64}", digest) is not None and digest != "0"*64
            and template.count(zero) == 1 and validator == template.replace(zero, pin),
            "Composed validator template differs")
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= active - protected and all(current[p][:2] == REGULAR for p in changed),
            "Composed successor changed protected source or compiler evidence")
    return sorted(changed)


def read_blob(repo, inventory, path):
    return git(repo, "cat-file", "blob", inventory[path][2])


def inspect(repo, head):
    for ref, want in ((BASE, BASE_TREE), (STEP, STEP_TREE), (PUBLICATION, PUBLICATION_TREE)):
        require(combined.value(repo, "rev-parse", ref + "^{tree}") == want,
                "Composed parent tree differs: " + ref)
    for parent in (STEP, PUBLICATION):
        git(repo, "merge-base", "--is-ancestor", BASE, parent)
        git(repo, "merge-base", "--is-ancestor", parent, head)
    require(combined.value(repo, "merge-base", STEP, PUBLICATION) == BASE,
            "Composition common predecessor differs")
    step_report = step4_scope.inspect(repo, STEP)
    pub_report = publication_scope.inspect(repo, PUBLICATION)
    require(step_report["checked_commit"] == STEP and pub_report["checked_commit"] == PUBLICATION
            and step_report["step4_proof_acceptance"] is False
            and pub_report["proof_acceptance"] is False,
            "Parent source receipts or proof authority differ")
    legacy, active, _ = integrated.baseline(repo)
    protected = integrated.REGISTERED_SHARDS
    require(len(active) == 77 and len(protected) == 16 and protected <= active,
            "Canonical inventory differs")
    immutable = active | combined.historical.round6.FROZEN_PRODUCTS
    base, step, pub, current = (tree(repo, r) for r in (BASE, STEP, PUBLICATION, head))
    require(POLICY in current and SELF in current, "Missing composition seal")
    raw = read_blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Composition policy bytes differ")
    policy = load_bytes(raw)
    require(set(policy) == {"schema", "base", "step", "publication", "authored",
                            "authored_tree", "conflicts", "added"}
            and (policy["schema"],policy["base"],policy["step"],policy["publication"])
            == (SCHEMA,BASE,STEP,PUBLICATION), "Composition policy identity differs")
    authored_head = policy["authored"]
    require(isinstance(authored_head, str) and re.fullmatch(r"[0-9a-f]{40}", authored_head),
            "Composed authored identity invalid")
    require(combined.value(repo, "show", "-s", "--format=%P", authored_head).split() == [STEP, PUBLICATION]
            and combined.value(repo, "rev-parse", authored_head+"^{tree}") == policy["authored_tree"],
            "Authored composition parents or tree differ")
    git(repo, "merge-base", "--is-ancestor", authored_head, head)
    require(set(policy["conflicts"]) == CONFLICTS and set(policy["added"]) == ADDED,
            "Reviewed composition paths differ")
    require(policy["added"][EXTERNAL_CLAIMS_AUDIT] == [*REGULAR, EXTERNAL_CLAIMS_BLOB],
            "Historical Step 4 research note differs from the reviewed donor")
    resolutions = {p: tuple(row) for p,row in policy["conflicts"].items()}
    expected = merge_parent_trees(base,step,pub,resolutions,immutable)
    require(ADDED.isdisjoint(expected) and POLICY not in expected,
            "Composition additions already exist")
    for p,row in policy["added"].items():
        require(len(row)==3 and tuple(row[:2])==REGULAR and re.fullmatch(r"[0-9a-f]{40}",row[2]),
                "Reviewed composition source blob differs")
        expected[p]=tuple(row)
    authored = tree(repo,authored_head)
    require(authored == expected, "Authored composition differs from the exact reviewed union")
    generated = seal_continuation(authored,current,active,protected,
                                  read_blob(repo,authored,SELF),read_blob(repo,current,SELF),POLICY_SHA256)
    added = set(step_report["delta"]["added"]) | set(pub_report["delta"]["added"]) | ADDED | {POLICY}
    edited = (set(step_report["delta"]["edited"]) | set(pub_report["delta"]["edited"]) | CONFLICTS) - added
    step_report.update(checked_commit=head,checked_tree=combined.value(repo,"rev-parse",head+"^{tree}"),
        path_policy=POLICY_SHA256, composition_source_epoch=SCHEMA, composition_step_parent=STEP,
        composition_publication_parent=PUBLICATION, composition_authored=authored_head,
        composition_generated_continuation=generated,
        step4_parent_path_policy=step_report["path_policy"], publication_parent_path_policy=pub_report["path_policy"],
        publication_commit=pub_report["publication_commit"], publication_tree=pub_report["publication_tree"],
        publication_source_epoch=pub_report["publication_source_epoch"],
        step4_proof_acceptance=False,proof_acceptance=False,independent_approval=False,canonical_admission=False,
        generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
        delta={"added":sorted(added),"edited":sorted(edited),"deleted":[],
               "generated":sorted(p for p in active if current[p]!=legacy[p])})
    return step_report

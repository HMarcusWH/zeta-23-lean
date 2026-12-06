"""Authenticate the December publication and its reviewed documentation successor."""

from hashlib import sha256
import re

from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require
from . import merge_all_scope as integrated
from . import round7_minimum_sufficient_scope_v8 as previous
from . import source_scope as combined

NATIVE = "4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af"
NATIVE_TREE = "9d20fb60fd48d0645dce3ba6ea985081c782ae8e"
PUBLICATION = "1da0bcb38aad454cb84682053bccc2118dcfe065"
PUBLICATION_TREE = "ccaed3f53062b44ea1120eb053ac2ea171eadc90"
RELEASE_DIRECTORY = "papers/2026-12-04/"
SCHEMA = "DECEMBER_2026_PUBLICATION_DOCUMENTATION_V1"
POLICY = combined.PREFIX + "DECEMBER_PUBLICATION_SCOPE.json"
VALIDATOR = combined.PREFIX + "december_publication_scope.py"
POLICY_SHA256 = "30a01767160bf2b4728daea45b1f6595dd12bc91eaf67c90d5c97c21178bc936"


def validate_template(raw_validator, policy_sha256, expected_digest):
    pin = ('POLICY_SHA256 = "' + policy_sha256 + '"\n').encode("ascii")
    require(raw_validator.count(pin) == 1, "December policy pin differs")
    template = raw_validator.replace(pin, b'POLICY_SHA256 = "<december-policy-sha256>"\n')
    require(sha256(template).hexdigest() == expected_digest,
            "December source validator template differs")


def apply_reviewed_delta(source, delta):
    """Construct the exact reviewed tree from two path-to-Git-blob tables."""
    require(isinstance(delta, dict) and set(delta) == {"added", "edited"}
            and all(isinstance(table, dict) for table in delta.values()),
            "Invalid December source delta")
    added, edited = delta["added"], delta["edited"]
    require(added.keys().isdisjoint(source) and edited.keys() <= source.keys(),
            "December source additions or edits have incorrect preimages")
    result = dict(source)
    for path, blob in (added | edited).items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Invalid December Git blob for " + path)
        row = (*combined.REGULAR, blob)
        if path in edited:
            require(source[path][:2] == combined.REGULAR and source[path] != row,
                    "December edit has incompatible mode or identical content: " + path)
        result[path] = row
    return result


def inspect(repo, head):
    """Report the historical formal scope and exact additional publication paths."""
    for rev, expected_tree in ((NATIVE, NATIVE_TREE), (PUBLICATION, PUBLICATION_TREE)):
        require(combined.value(repo, "rev-parse", rev + "^{tree}") == expected_tree,
                "December source tree identity differs: " + rev)
    git(repo, "merge-base", "--is-ancestor", NATIVE, PUBLICATION)
    git(repo, "merge-base", "--is-ancestor", PUBLICATION, head)

    native = tree(repo, NATIVE)
    publication = tree(repo, PUBLICATION)
    current = tree(repo, head)
    require(POLICY in current and VALIDATOR in current
            and all(current[p][:2] == combined.REGULAR for p in (POLICY, VALIDATOR)),
            "December source policy or validator missing or mode changed")
    raw_policy = git(repo, "cat-file", "blob", current[POLICY][2])
    require(sha256(raw_policy).hexdigest() == POLICY_SHA256, "December source policy digest differs")
    policy = load_bytes(raw_policy)
    require(set(policy) == {"schema", "native", "native_tree", "publication", "publication_tree",
                            "publication_delta", "documentation_delta", "validator_template_sha256"}
            and (policy["schema"], policy["native"], policy["native_tree"],
                 policy["publication"], policy["publication_tree"])
            == (SCHEMA, NATIVE, NATIVE_TREE, PUBLICATION, PUBLICATION_TREE),
            "December source policy identity differs")
    validate_template(git(repo, "cat-file", "blob", current[VALIDATOR][2]), POLICY_SHA256,
                      policy["validator_template_sha256"])

    release = policy["publication_delta"]
    require(apply_reviewed_delta(native, release) == publication,
            "December publication delta differs from the merged release")
    require(len(release["added"]) == 96 and all(p.startswith(RELEASE_DIRECTORY) for p in release["added"])
            and set(release["edited"]) == {"papers/README.md", "docs/CURRENT_STATE.md"},
            "December publication path scope differs")

    historical = previous.inspect(repo, NATIVE)
    legacy, active, _archive = integrated.baseline(repo)
    documentation = policy["documentation_delta"]
    authored = apply_reviewed_delta(publication, documentation)
    docs_paths = documentation["added"].keys() | documentation["edited"].keys()
    require(docs_paths.isdisjoint(active | combined.historical.round6.FROZEN_PRODUCTS | {VALIDATOR, POLICY})
            and not any(p.endswith((".lean", ".lean.in")) for p in docs_paths)
            and {VALIDATOR, POLICY}.isdisjoint(publication),
            "December documentation overlaps protected sources or seal")
    # The policy digest and normalized validator template above identify these
    # two rows without requiring a file to contain its own hash.
    authored.update({path: current[path] for path in (VALIDATOR, POLICY)})
    integrated.generated_delta(authored, current, active)

    added = (set(historical["delta"]["added"]) | release["added"].keys()
             | documentation["added"].keys() | {POLICY, VALIDATOR})
    edited = ((set(historical["delta"]["edited"]) | release["edited"].keys()
               | documentation["edited"].keys()) - added)
    historical.update({
        "checked_commit": head,
        "checked_tree": combined.value(repo, "rev-parse", head + "^{tree}"),
        "path_policy": POLICY_SHA256,
        "publication_commit": PUBLICATION,
        "publication_tree": PUBLICATION_TREE,
        "publication_source_epoch": SCHEMA,
        "delta": {"added": sorted(added), "edited": sorted(edited), "deleted": [],
                  "generated": sorted(p for p in active if current[p] != legacy[p])},
    })
    return historical

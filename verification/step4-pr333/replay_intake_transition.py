"""Authenticate reviewed proof-body repairs without retargeting old intakes.

Every other owner/source remains under replay_successor's original checks.
The original records retain their historical blobs. A repaired descendant must
carry the exact reviewed postimage; restoring the old bytes is not permitted.
This establishes source provenance only, never compiler or proof acceptance.
"""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

BASE = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"
BASE_TREE = "dcc6826a53ded515ac119e8e3b0c81c348c8fb75"
REPAIR = "85db4e6542060c5cfec3c321610fc81a62bbf575"
REPAIR_TREE = "575ce5f99cba0469b3ee820b6925c5b4485bf067"
SCHEMA = "PR333_REPLAY_INTAKE_TRANSITION_V1"
MANIFEST_SHA256 = "85233d4532a96e651fb65de9cee8d049e22173a1dd7d707a6b8426375fb49a60"
MANIFEST = Path(__file__).with_name("ci") / "REPLAY_INTAKE_REPAIRS_20261214.json"
PREFIX = "Zeta23Arithmetic/Research/Step4Compression/Continuation/"
OWNERS = {
    PREFIX + "M49AttributedHandoff.lean": "M49-ATTRIBUTED-PROVENANCE",
    PREFIX + "M53ActualPeriodComplement.lean": "M53-ACTUAL-COMPLETION",
    PREFIX + "M53EmptyCompletion.lean": "M53-ACTUAL-COMPLETION",
    PREFIX + "M54ActualPeriodSelfTest.lean": "M54-SHARP-PERIOD",
}
PERIOD_BASE = "6ac0d1b41d77f40bc446dd6c17273e24cb218457"
PERIOD_BLOBS = {
    PREFIX + "M53ActualPeriodComplement.lean": "d5a3b73e30a79370f73efdf3ca4862c1ff669f25",
    PREFIX + "M54ActualPeriodSelfTest.lean": "d72df5f0b46e9c8f0c8fbb9a9d274fdf7a322a71",
}


PERIOD_V2_BASE = "acae20522c6194f331d6a83fd6e79174afb25f9f"
PERIOD_V2_BLOBS = {
    PREFIX + "M53ActualPeriodComplement.lean": "55c9397d447b00986497116fd5804617375716ea",
    PREFIX + "M54ActualPeriodSelfTest.lean": "3da4a71bdbb5770174eb5ba9d6a56c4733bef69a",
}
HANDOFFS = {
    PREFIX + "M53Handoff.lean": ("M53-TAGGED-HANDOFF", "6447aab5656db259f554ebda2fc967cab9bdf84d", 1),
    PREFIX + "M54SharpHandoff.lean": ("M54-SHARP-HANDOFF", "69869652149a2a8adbdd854da86a1c4831bd9fcb", 2),
}
SOURCES = frozenset(OWNERS) | frozenset(HANDOFFS)
PERIOD_V3_BASE = "77e705cddb6cde8d29e1888fd1dac6fc9fb7b966"
PERIOD_V3_BLOBS = {
    PREFIX + "M53ActualPeriodComplement.lean": "da2558221fe5d4b7fc85469a0af80f81179e1196",
    PREFIX + "M54ActualPeriodSelfTest.lean": "1275cac2ff265723af896068f3230daafac535a0",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def is_ancestor(repo, ancestor, head):
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo),
        "merge-base", "--is-ancestor", ancestor, head], capture_output=True)
    require(result.returncode in (0, 1), "Replay repair ancestry is unavailable")
    return result.returncode == 0


def manifest(raw=None):
    raw = MANIFEST.read_bytes() if raw is None else raw
    require(sha256(raw).hexdigest() == MANIFEST_SHA256, "Replay intake transition manifest changed")
    value = json.loads(raw)
    require(value["schema"] == SCHEMA and value["baseline"] == BASE
            and value["baseline_tree"] == BASE_TREE and value["repair"] == REPAIR
            and value["repair_tree"] == REPAIR_TREE
            and all(value[key] is False for key in ("original_frozen_records_changed",
                "public_declaration_headers_changed", "proof_acceptance", "scientific_admission")),
            "Replay intake transition identity or disposition differs")
    rows = value["transitions"]
    require(len(rows) == 4 and {row["path"]: row["owner"] for row in rows} == OWNERS,
            "Replay intake transition denominator differs")
    return {row["path"]: row for row in rows}


def declaration_headers(data):
    """The ten public theorem headers in these four exact files, byte-for-byte."""
    starts = [match.start() for match in re.finditer(
        rb"^(?:private |protected )?(?:theorem|lemma) ", data, re.M)]
    result = []
    for index, start in enumerate(starts):
        end = data.find(b":=", start)
        require(end >= 0 and (index + 1 == len(starts) or end < starts[index + 1]),
                "Replay intake declaration boundary differs")
        result.append(data[start:end])
    return result


def checked_transition(row, owner, frozen_blob, view):
    path = row["path"]
    require(path in OWNERS and owner == OWNERS[path] == row["owner"]
            and frozen_blob == row["frozen_blob"], "Replay intake owner or original pin differs")
    if view["active_blob"] == frozen_blob:
        require(not view["repair_ancestor"], "Replay intake rollback after reviewed repair")
        return None
    require(view["base_ancestor"] and view["repair_ancestor"],
            "Replay intake repair is outside reviewed ancestry")
    require(view["baseline_tree"] == BASE_TREE and view["repair_tree"] == REPAIR_TREE
            and view["repair_parents"] == [BASE], "Replay intake repair parent or tree differs")
    require(view["baseline_blob"] == frozen_blob
            and view["repair_blob"] == view["active_blob"] == row["repaired_blob"],
            "Replay intake preimage or exact reviewed postimage differs")
    before, after = view["before"], view["after"]
    require(sha256(before).hexdigest() == row["before_sha256"]
            and sha256(after).hexdigest() == row["after_sha256"]
            and view["current"] == after, "Replay intake source bytes differ")
    headers = declaration_headers(before)
    require(headers == declaration_headers(after) and len(headers) == row["declaration_count"]
            and sha256(b"\0".join(headers)).hexdigest() == row["declaration_headers_sha256"],
            "Replay intake changed a public declaration header")
    return {"schema": SCHEMA, "manifest_sha256": MANIFEST_SHA256,
            "predecessor": BASE, "repair": REPAIR, "historical_blob": frozen_blob,
            "effective_blob": view["active_blob"], "declaration_count": len(headers),
            "declaration_headers_sha256": row["declaration_headers_sha256"],
            "proof_acceptance": False, "scientific_admission": False}


def authenticate(repo, head, source, frozen_blob, owner):
    rows = manifest()
    require(source in SOURCES, "Unregistered replay intake transition")
    require(re.fullmatch(r"[0-9a-f]{40}", head), "Replay intake head must be an exact commit")
    revision = lambda ref: git(repo, "rev-parse", ref).decode().strip()
    active = revision(head + ":" + source)
    current = git(repo, "show", head + ":" + source)
    if source in PERIOD_V3_BLOBS and head != PERIOD_V3_BASE and is_ancestor(repo, PERIOD_V3_BASE, head):
        # Recheck the complete period or handoff history at the generated V2
        # commit before accepting a new proof body under the same declarations.
        original = authenticate(repo, PERIOD_V3_BASE, source, frozen_blob, owner)
        previous = PERIOD_V3_BASE + ":" + source
        require(original and original["effective_blob"] == revision(previous)
                and active == PERIOD_V3_BLOBS[source] and active != original["effective_blob"]
                and declaration_headers(current) == declaration_headers(git(repo, "show", previous)),
                "Period replay candidate differs from the third reviewed repair")
        return {**original, "period_v3_predecessor": PERIOD_V3_BASE,
                "period_v2_blob": original["effective_blob"], "effective_blob": active}
    if source in HANDOFFS:
        expected_owner, expected_blob, count = HANDOFFS[source]
        require((owner, frozen_blob) == (expected_owner, expected_blob),
                "Period handoff owner or original pin differs")
        if head == PERIOD_V2_BASE or not is_ancestor(repo, PERIOD_V2_BASE, head):
            require(active == frozen_blob, "Unexpected historical period handoff")
            return None
        # The determinant interfaces take the inverse in ℂ. Only these
        # applications may change, with no edits to the surrounding proof.
        before = git(repo, "show", PERIOD_V2_BASE + ":" + source)
        call = b"m49_gamma_height w"
        require(revision(PERIOD_V2_BASE + ":" + source) == frozen_blob
                and before.count(call) == count
                and current == before.replace(call, b"m49_gamma_height_donor w")
                and declaration_headers(before) == declaration_headers(current),
                "Period handoff differs from the reviewed height conversion")
        return {"predecessor": PERIOD_V2_BASE, "historical_blob": frozen_blob,
                "effective_blob": active, "proof_acceptance": False, "scientific_admission": False}
    if source in PERIOD_V2_BLOBS and head != PERIOD_V2_BASE and is_ancestor(repo, PERIOD_V2_BASE, head):
        original = authenticate(repo, PERIOD_V2_BASE, source, frozen_blob, owner)
        require(original and original["effective_blob"] == PERIOD_BLOBS[source]
                and active == PERIOD_V2_BLOBS[source]
                and declaration_headers(current) == declaration_headers(git(repo, "show", PERIOD_V2_BASE + ":" + source)),
                "Period replay candidate differs from the second reviewed repair")
        return {**original, "period_v2_predecessor": PERIOD_V2_BASE,
                "period_v1_blob": original["effective_blob"], "effective_blob": active}
    view = {
        "active_blob": active,
        "base_ancestor": is_ancestor(repo, BASE, head),
        "repair_ancestor": is_ancestor(repo, REPAIR, head),
        "baseline_tree": revision(BASE + "^{tree}"),
        "repair_tree": revision(REPAIR + "^{tree}"),
        "repair_parents": git(repo, "show", "-s", "--format=%P", REPAIR).decode().split(),
        "baseline_blob": revision(BASE + ":" + source),
        "repair_blob": revision(REPAIR + ":" + source),
        "before": git(repo, "show", BASE + ":" + source),
        "after": git(repo, "show", REPAIR + ":" + source),
        "current": current,
    }
    if source in PERIOD_BLOBS and head != PERIOD_BASE and is_ancestor(repo, PERIOD_BASE, head):
        # Validate the original transition at its exact pre-update checkout.
        original = authenticate(repo, PERIOD_BASE, source, frozen_blob, owner)
        require(original and view["active_blob"] == PERIOD_BLOBS[source]
                and declaration_headers(view["current"]) == declaration_headers(view["after"]),
                "Period replay candidate differs from the reviewed successor")
        return {**original, "intermediate_blob": original["effective_blob"],
                "period_predecessor": PERIOD_BASE, "effective_blob": view["active_blob"]}
    return checked_transition(rows[source], owner, frozen_blob, view)

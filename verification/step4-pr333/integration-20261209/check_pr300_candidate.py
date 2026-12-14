"""Join PR300 evidence on an authenticated current source, without release authority.

The frozen post299 composite and release validators retain their historical
schemas. This successor accepts only the two source profiles authenticated by
check_legacy_source. It preserves their identities instead of relabelling an
integrated inspection as a historical V3 inspection.

Each successful workflow job binds its actual output bytes to its controller
source and run/attempt. These bindings are consistency receipts, not signatures
or independent proof of job execution. The aggregate also requires the exact
successful GitHub dependency inventory and freshly authenticates its checkout.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re

import check_legacy_source as source_check
from research.RHRC.integration.opica_composition.canonical import (
    MAX_BYTES, canonical_bytes, load_bytes, require,
)
from research.RHRC.integration.opica_composition.post299 import composite_candidate as legacy

SCHEMA = "PR333_POST299_COMPOSITE_EVIDENCE_CANDIDATE_V2"
BINDING_SCHEMA = "PR333_POST299_WORKFLOW_EVIDENCE_BINDING_V1"
WORKFLOW = ".github/workflows/rhrc_post300_runtime_portability_candidate.yml"
LEGACY_COMPOSITE_SCHEMA = "OPICA5_POST299_COMPOSITE_EVIDENCE_CANDIDATE_V1"
JOB_IDS = {
    "formal": "accepted-baseline-and-current-parity-candidate",
    "numeric": "fresh-v2-independent",
    "generated": "current-generated-state-gate",
}
REQUIRED_JOBS = frozenset({"candidate-portability-only", *JOB_IDS.values()})
FILES = {
    "formal": (
        "historical-v1.json", "current-source.json", "current-source-compatibility.json",
        "current-parity-axioms.txt",
    ),
    "numeric": (
        "fresh-result.json", *("fresh-refined/" + case + ".json" for case in legacy.CASE_IDS),
    ),
    "generated": (
        "post299-source-rhkg.json", "rhkg-checked-head.txt", "rhkg-checked-tree.txt",
        "rhkg-derived-check.log",
    ),
}


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def same_json(left, right):
    # Python equality aliases True with 1 and False with 0. Evidence identities
    # require the original JSON types as well as their values.
    return canonical_bytes(left) == canonical_bytes(right)


def workflow_identity(run_id, attempt):
    require(type(run_id) is str and re.fullmatch(r"[1-9][0-9]*", run_id) is not None,
            "Missing canonical workflow run identity")
    require(type(attempt) is str and re.fullmatch(r"[1-9][0-9]*", attempt) is not None,
            "Missing canonical workflow attempt")
    return {"workflow": WORKFLOW, "run_id": run_id, "attempt": int(attempt)}


def source_identity(source, compatibility):
    # This projection is called only after verify_inspection. Its historical
    # contract binds the old base, which must not replace the current base.
    return {
        "source_schema": source["schema"],
        "checked_commit": source["checked_commit"],
        "checked_tree": source["checked_tree"],
        "path_policy": source["path_policy"],
        "manifest_sha256": source["manifest_sha256"],
        "source_inspection_sha256": sha256(canonical_bytes(source)),
        "source_compatibility_sha256": sha256(canonical_bytes(compatibility)),
        "historical_contract": compatibility["historical_contract"],
    }


def authenticate_source(repo, source=None, compatibility=None):
    if source is None:
        source = source_check.cli.validate_descendant(repo, require_clean=True)
    verified = source_check.verify_inspection(repo, source)
    if compatibility is not None:
        require(same_json(compatibility, verified),
                "Saved source compatibility differs from fresh authentication")
    return source, verified


def read_evidence(repo, path):
    path = source_check.cli.external(repo, path)
    require(path.is_file() and path.stat().st_size <= MAX_BYTES,
            "Missing, nonregular or oversized PR300 evidence file: " + str(path))
    raw = path.read_bytes()
    require(len(raw) <= MAX_BYTES, "PR300 evidence exceeds byte budget")
    return raw


def read_group(repo, directory, role):
    require(role in FILES, "Unknown PR300 evidence role")
    # Additional diagnostics may be retained by Actions; only this complete,
    # fixed output inventory participates in the acceptance candidate.
    return {name: read_evidence(repo, directory / name) for name in FILES[role]}


def check_group(role, files, source, compatibility):
    require(role in FILES and type(files) is dict and set(files) == set(FILES[role]),
            "Incomplete PR300 evidence file inventory")
    require(all(type(raw) is bytes and len(raw) <= MAX_BYTES for raw in files.values()),
            "Malformed PR300 evidence bytes")
    if role == "formal":
        require(same_json(load_bytes(files["current-source.json"]), source),
                "Formal inspection differs from authenticated source")
        require(same_json(load_bytes(files["current-source-compatibility.json"]), compatibility),
                "Formal compatibility receipt differs from authenticated source")
        baseline = load_bytes(files["historical-v1.json"])
        legacy.baseline_check(baseline)
        require(type(baseline["run_id"]) is int and type(baseline["run_attempt"]) is int,
                "Historical workflow identity has noninteger JSON types")
        legacy.formal_axioms(files["current-parity-axioms.txt"].decode("utf-8"))
    elif role == "numeric":
        numeric = load_bytes(files["fresh-result.json"])
        legacy.numerical_check(numeric)
        for case in legacy.CASE_IDS:
            require(sha256(files["fresh-refined/" + case + ".json"]) ==
                    numeric["direct_case_sha256"][case],
                    "Independent numerical case bytes differ: " + case)
    else:
        require(same_json(load_bytes(files["post299-source-rhkg.json"]), source),
                "Generated inspection differs from authenticated source")
        require(files["rhkg-checked-head.txt"] == (source["checked_commit"] + "\n").encode()
                and files["rhkg-checked-tree.txt"] == (source["checked_tree"] + "\n").encode(),
                "Generated-state evidence names another head/tree")
        lines = files["rhkg-derived-check.log"].decode("utf-8").splitlines()
        require(bool(lines) and lines[-1] == "RHRC DERIVED STATE: PASS",
                "Missing successful transactional derived-state check")


def evidence_binding(role, files, source, compatibility, run_id, attempt):
    check_group(role, files, source, compatibility)
    return {
        "schema": BINDING_SCHEMA,
        "status": "PASS_SCOPED_EVIDENCE_BINDING_ONLY",
        "role": role,
        "job_id": JOB_IDS[role],
        "execution": workflow_identity(run_id, attempt),
        "source": source_identity(source, compatibility),
        "files": {name: {"bytes": len(raw), "sha256": sha256(raw)}
                  for name, raw in sorted(files.items())},
        "proof_acceptance": False,
        "full_round4_accepted": False,
        "canonical_admission": False,
        "independent_approval": False,
        "successor_human_review": "PENDING",
        "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
    }


def verify_binding(role, record, files, source, compatibility, run_id, attempt):
    expected = evidence_binding(role, files, source, compatibility, run_id, attempt)
    require(same_json(record, expected),
            "PR300 " + role + " binding differs in source, bytes, run, attempt or authority")


def successful_prerequisites(jobs):
    require(type(jobs) is dict and set(jobs) == REQUIRED_JOBS,
            "Incomplete PR300 prerequisite job inventory")
    require(all(type(row) is dict and row.get("result") == "success" for row in jobs.values()),
            "A mandatory PR300 prerequisite failed, was skipped or was cancelled")


def assemble(repo, groups, bindings, run_id, attempt, prerequisites):
    successful_prerequisites(prerequisites)
    workflow_identity(run_id, attempt)
    require(type(groups) is dict and type(bindings) is dict and
            set(groups) == set(bindings) == set(FILES), "Missing PR300 evidence group")
    formal = groups["formal"]
    require(type(formal) is dict and set(formal) == set(FILES["formal"]),
            "Incomplete formal evidence")
    source, compatibility = authenticate_source(
        repo, load_bytes(formal["current-source.json"]),
        load_bytes(formal["current-source-compatibility.json"]))
    for role in FILES:
        verify_binding(role, bindings[role], groups[role], source, compatibility, run_id, attempt)
    baseline = load_bytes(formal["historical-v1.json"])
    numeric = load_bytes(groups["numeric"]["fresh-result.json"])
    head, tree = source["checked_commit"], source["checked_tree"]
    if source["schema"] == source_check.LEGACY_SCHEMA:
        # Preserve the frozen V1 interface for the historical PR300/301 release
        # gate. It still performs its own source, history and theorem checks.
        result = legacy.assemble(repo, source, baseline, numeric,
                                 formal["current-parity-axioms.txt"].decode("utf-8"),
                                 head, tree, run_id, attempt)
    else:
        require(source["schema"] == source_check.INTEGRATED_SCHEMA,
                "Unsupported integrated composite source")
        result = {
            "schema": SCHEMA,
            "status": "PASS_COMPOSITE_EVIDENCE_PENDING_INDEPENDENT_REVIEW",
            "authority": "HISTORICAL_FULL_V1_REGRESSION_PLUS_NEW_V2_NUMERICS_PLUS_CURRENT_LEAN_ONLY",
            "current_head": head, "current_tree": tree,
            "workflow_run_id": run_id, "workflow_attempt": int(attempt),
            "frozen_subject": legacy.FROZEN_HEAD, "frozen_tree": legacy.FROZEN_TREE,
            "full_historical_v1_jobs": 15,
            "independent_source_cases": numeric["independently_recomputed_cases"],
            "direct_interval_containments": numeric["contained_interval_comparisons"],
            "current_source_policy_digest": source["path_policy"],
            "source_policy_schema": source["schema"],
            "case_digests": numeric["direct_case_sha256"],
            "independent_release_review": "PENDING",
            "generated_state_release_check": "SEPARATE_REQUIRED_GATE",
            "merge_ready": False, "RH": "OPEN", "Step4": "OPEN",
        }
    result.update({
        "source_compatibility": compatibility,
        "evidence_bindings": bindings,
        "evidence_binding_sha256": {role: sha256(canonical_bytes(bindings[role])) for role in FILES},
        "prerequisite_results": {name: "success" for name in sorted(REQUIRED_JOBS)},
        "generated_state_check": "PASS_CURRENT_HEAD_TRANSACTIONAL_DERIVED_STATE",
        "proof_acceptance": False, "full_round4_accepted": False,
        "canonical_admission": False, "independent_approval": False, "C1": "OPEN",
    })
    return result


def write_new(repo, path, result):
    output = source_check.cli.external(repo, path)
    require(not output.exists(), "Refuse to replace an existing PR300 evidence receipt")
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        stream.write(canonical_bytes(result) + b"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    bind = commands.add_parser("bind", help="Bind one successfully checked job's output files")
    bind.add_argument("--role", choices=tuple(FILES), required=True)
    bind.add_argument("--directory", type=Path, required=True)
    aggregate = commands.add_parser("assemble", help="Authenticate and join all three output groups")
    for role in FILES:
        aggregate.add_argument("--" + role, type=Path, required=True)
    aggregate.add_argument("--prerequisites", required=True, help="Exact toJSON(needs) from Actions")
    for command in (bind, aggregate):
        command.add_argument("--repo", type=Path, required=True)
        command.add_argument("--run-id", required=True)
        command.add_argument("--attempt", required=True)
        command.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    if args.command == "bind":
        files = read_group(repo, args.directory, args.role)
        if args.role == "formal":
            source, compatibility = authenticate_source(
                repo, load_bytes(files["current-source.json"]),
                load_bytes(files["current-source-compatibility.json"]))
        elif args.role == "generated":
            source, compatibility = authenticate_source(repo, load_bytes(files["post299-source-rhkg.json"]))
        else:
            source, compatibility = authenticate_source(repo)
        result = evidence_binding(args.role, files, source, compatibility, args.run_id, args.attempt)
    else:
        directories = {role: getattr(args, role) for role in FILES}
        groups = {role: read_group(repo, directories[role], role) for role in FILES}
        bindings = {role: load_bytes(read_evidence(repo, directories[role] / (role + "-binding.json")))
                    for role in FILES}
        result = assemble(repo, groups, bindings, args.run_id, args.attempt,
                          load_bytes(args.prerequisites.encode("utf-8")))
    write_new(repo, args.output, result)
    print(result["status"] + "; independent review pending; RH/C1/Step4 OPEN")


if __name__ == "__main__":
    main()

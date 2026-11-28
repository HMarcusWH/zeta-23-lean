#!/usr/bin/env python3
"""Bind compact proof receipts to one exact head, staged source, and CI attempt."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path

ALTERNATE_ROUTES = {"alternate-windows": "windows", "alternate-displacement": "displacement"}
ROLES = ("source", "common", "independent", *ALTERNATE_ROUTES)
ROOTS = (
    "Zeta23.RHReference.compact_literal_eventual_upper",
    "Zeta23.RHReference.compact_literal_windows",
    "Zeta23.RHReference.displacement_le_of_cofinal_energy_upper",
    "Zeta23.RHReference.riemannHypothesis_compact_windows",
    "Zeta23.RHReference.riemannHypothesis_compact_displacement",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            result.update(block)
    return result.hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def identity(source, head, run, attempt):
    require(source["schema"] == "COMPACT_WINDOW_STAGE_V1" and source["head"] == head,
            "compact source identity mismatch")
    return {"head": head, "tree": source["tree"], "run": run, "attempt": attempt}


def files(directory):
    found = {}
    for path in sorted(directory.rglob("*")):
        require(not path.is_symlink(), "symlink in evidence")
        if path.is_file() and path != directory / "job.json":
            found[path.relative_to(directory).as_posix()] = digest(path)
    return found


def check_job(job, role, expected):
    require(job["schema"] == "COMPACT_WINDOW_JOB_V1" and job["role"] == role
            and job["result"] == "PASS"
            and all(job.get(key) == value for key, value in expected.items()),
            "wrong, missing, stale, or nonpassing compact job: " + role)


def required_files(role):
    require(role in ROLES, "invalid compact role")
    required = ["source.json", "strict/source.json", "strict/r7-source.json", "commands.log"]
    if role != "source":
        required += ["pins-before.log", "pins-after.log", "lean-version.log"]
    if role in ("common", "independent"):
        required += ["terminal.log", "expected.log", "audit.log", "smoke.log", "stock-kernel.log"]
        required += [f"audit/{root}.{ext}" for root in ROOTS for ext in ("json", "edges.jsonl")]
    if role == "independent":
        required += ["fresh-kernel.log"]
    if role in ALTERNATE_ROUTES:
        required += ["checker/checker-preflight-pass.txt", "checker/checker-environment.json",
                     f"{ALTERNATE_ROUTES[role]}-comparator.log"]
    return set(required)


def receipt(role, directory):
    require(role in ROLES and not (directory / "job.json").exists(), "invalid or reused role")
    ident = identity(read(directory / "source.json"), os.environ["SOURCE_SHA"],
                     os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"])
    present = files(directory)
    require(required_files(role) <= present.keys(), "incomplete compact phase evidence")
    write(directory / "job.json", {"schema": "COMPACT_WINDOW_JOB_V1", "role": role,
                                    **ident, "result": "PASS", "files": present})


def audit_receipt(path, root):
    data = read(path)
    require(data["schema"] == "COMPACT_WINDOW_AUDIT_V1" and data["root"] == root
            and set(data["axioms"]) <= AXIOMS and data["count"] > 0
            and data["complete_structural_edges"] is True, "invalid full proof audit")
    if root in ROOTS[-2:]:
        require(data["exact_rh"] is True and data["type"] == "RiemannHypothesis",
                "terminal audit is not exact stock RH")
    return data


def compare(directory, output):
    run, attempt, head = (os.environ[k] for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "SOURCE_SHA"))
    paths = {role: directory / f"compact-window-{role}-{run}-{attempt}" for role in ROLES}
    source = paths["source"] / "source.json"
    ident = identity(read(source), head, run, attempt)
    receipts = {}
    for role, path in paths.items():
        require((path / "job.json").is_file(), "missing compact role receipt: " + role)
        job = read(path / "job.json")
        check_job(job, role, ident)
        require(job["files"] == files(path), "artifact bytes differ: " + role)
        require(required_files(role) <= job["files"].keys(), "incomplete compact phase evidence: " + role)
        for rel in ("source.json", "strict/source.json", "strict/r7-source.json"):
            require(job["files"][rel] == digest(paths["source"] / rel), "source drift: " + role)
        receipts[role] = job
    for role in ("common", "independent"):
        for root in ROOTS:
            audit_receipt(paths[role] / f"audit/{root}.json", root)
            for ext in ("json", "edges.jsonl"):
                name = f"audit/{root}.{ext}"
                require(receipts["common"]["files"][name] == receipts["independent"]["files"][name],
                        "independent dependency audit differs: " + name)
        require("COMPACT_WINDOW_AUDIT_CONTROLS_PASS" in (paths[role] / "smoke.log").read_text(),
                "missing audit negative controls")
    fresh = (paths["independent"] / "fresh-kernel.log").read_text()
    require(fresh.count("COMPACT_FRESH_KERNEL_PASS") == 2, "missing fresh terminal replay")
    for role, route in ALTERNATE_ROUTES.items():
        alternate = paths[role]
        require("NATIVE_CHECKER_PREFLIGHT_PASS" in
                (alternate / "checker/checker-preflight-pass.txt").read_text(),
                "missing real checker preflight: " + route)
        commands = [line.strip() for line in (alternate / "commands.log").read_text().splitlines()
                    if line.startswith("lake comparator ")]
        require(commands == [f"lake comparator --config compact_comparator/{route}.json"],
                "wrong or ambiguous alternate comparator invocation: " + route)
        log = (alternate / f"{route}-comparator.log").read_text()
        require("Running nanoda kernel on solution" in log and "Your solution is okay!" in log,
                "missing exact alternate-kernel acceptance: " + route)
    write(output, {"schema": "COMPACT_WINDOW_REVIEW_PACKET_V1", **ident,
                   "disposition": "READY_FOR_MANUAL_COMPACT_COMPOSITION_REVIEW",
                   "source_sha256": digest(source), "roots": list(ROOTS),
                   "formal_validation": "PASS", "project_admission": "PENDING",
                   "jobs": {role: digest(path / "job.json") for role, path in paths.items()},
                   "scope": "Both exact stock RH compositions; shared compact arithmetic and Perron supplier. "
                            "Independent human review and project admission are separate."})
    print("COMPACT_WINDOW_FORMAL_VALIDATION_PASS", head, ident["tree"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="mode", required=True)
    job = sub.add_parser("receipt")
    job.add_argument("role", choices=ROLES)
    job.add_argument("directory", type=Path)
    aggregate = sub.add_parser("compare")
    aggregate.add_argument("directory", type=Path)
    aggregate.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.mode == "receipt":
        receipt(args.role, args.directory)
    else:
        compare(args.directory, args.output)

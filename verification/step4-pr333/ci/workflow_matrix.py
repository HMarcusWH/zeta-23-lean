"""Offline workflow inventory and optional local evidence preflight. Never dispatches."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from build_plan import git, tree

PINS = ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")
SOURCE_VARIABLES = re.compile(r"(?:SHA|TREE|HEAD|REF|SOURCE|TOOLCHAIN|FREEZE|COMMIT|EPOCH|ATTEMPT|RUN_ID)")
ACTION_INPUTS = {"ref", "repository", "name", "path", "run-id", "pattern", "fetch-depth",
                 "if-no-files-found", "python-version", "node-version", "toolchain", "retention-days"}


def job_info(job):
    row = {k: job[k] for k in ("name", "needs", "if", "runs-on", "uses", "strategy", "outputs",
                              "permissions", "environment", "timeout-minutes") if k in job}
    row["source_variables"] = {k: v for k, v in job.get("env", {}).items() if SOURCE_VARIABLES.search(k)}
    actions, commands = [], []
    for index, step in enumerate(job.get("steps", []), 1):
        if "uses" in step:
            inputs = {k: v for k, v in step.get("with", {}).items() if k in ACTION_INPUTS}
            actions.append({"step": index, "uses": step["uses"], "if": step.get("if"), "inputs": inputs})
        elif "run" in step:
            commands.append({"step": index, "label": step.get("name"), "if": step.get("if"),
                             "sha256": sha256(step["run"].encode()).hexdigest()})
    row["actions"] = actions
    row["shell_steps_requiring_review"] = commands
    return row


def matrix(source):
    try:
        import yaml
    except ImportError:
        raise SystemExit("Install PyYAML 6 in an isolated environment to generate a matrix.")
    paths = tree(source)
    pins = {}
    workflows = {}
    for path, oid in sorted(paths.items()):
        if path not in PINS and not re.fullmatch(r"\.github/workflows/[^/]+\.ya?ml", path):
            continue
        data = git("cat-file", "blob", oid)
        digest = sha256(data).hexdigest()
        if path in PINS:
            pins[path] = {"sha256": digest}
            if path == "lean-toolchain":
                pins[path]["version"] = data.decode().strip()
            if path == "lake-manifest.json":
                pins[path]["revisions"] = {p["name"]: p.get("rev") for p in json.loads(data)["packages"]}
            continue
        # BaseLoader keeps 'on' and all unevaluated GitHub expressions as text.
        spec = yaml.load(data, Loader=yaml.BaseLoader)
        workflows[path] = {
            "sha256": digest,
            "name": spec.get("name"),
            "events": spec["on"],
            "permissions": spec.get("permissions"),
            "concurrency": spec.get("concurrency"),
            "source_variables": {k: v for k, v in spec.get("env", {}).items() if SOURCE_VARIABLES.search(k)},
            "jobs": {name: job_info(job) for name, job in spec["jobs"].items()},
        }
    return {"schema": "workflow-inventory-v1", "source": source, "repository_pins": pins,
            "declarations_only": True, "proof_acceptance": False, "workflows": workflows}


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key}")
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def preflight(expected, receipt, files):
    """Match a trusted, external review specification against actual staged files."""
    fields = {"workflow", "job", "source_sha", "run_id", "run_attempt", "review", "files"}
    if not isinstance(expected, dict) or set(expected) != fields or expected != receipt:
        raise ValueError("unexpected evidence identity or manifest")
    for record in (expected, receipt):
        if any(type(record[k]) is not int or record[k] < 1 for k in ("run_id", "run_attempt")):
            raise ValueError("invalid run or attempt")
    if (expected["review"] != "approved" or not isinstance(expected["source_sha"], str)
            or not re.fullmatch("[0-9a-f]{40}", expected["source_sha"])
            or not all(isinstance(expected[k], str) and expected[k].strip() for k in ("workflow", "job"))
            or not isinstance(expected["files"], dict) or not expected["files"]):
        raise ValueError("missing reviewed source or evidence")
    if files.is_symlink() or not files.is_dir():
        raise ValueError("evidence root must be a regular directory")
    actual = {}
    for path in files.rglob("*"):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise ValueError("unexpected evidence file type")
        if path.is_file():
            digest = sha256()
            with path.open("rb") as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    digest.update(block)
            actual[path.relative_to(files).as_posix()] = digest.hexdigest()
    if actual != expected["files"]:
        raise ValueError("evidence files do not match the reviewed manifest")
    return {"local_bytes_match": True, "proof_acceptance": False, "release_authorized": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    generate = sub.add_parser("inventory")
    generate.add_argument("--source", help="full commit ID, defaults to HEAD")
    generate.add_argument("--check", type=Path, help="compare against a previously generated matrix")
    verify = sub.add_parser("preflight")
    for name in ("expected", "receipt", "files"):
        verify.add_argument(name, type=Path)
    args = parser.parse_args()
    if args.action == "inventory":
        report = matrix(args.source or git("rev-parse", "HEAD").decode().strip())
        if args.check:
            if json.dumps(read_json(args.check), sort_keys=True) != json.dumps(report, sort_keys=True):
                raise SystemExit("Workflow matrix differs from the requested source")
            report = {"inventory_match": True, "source": report["source"], "proof_acceptance": False}
    else:
        report = preflight(read_json(args.expected), read_json(args.receipt), args.files)
    print(json.dumps(report, indent=2, sort_keys=True))

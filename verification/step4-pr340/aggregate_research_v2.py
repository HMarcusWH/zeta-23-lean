#!/usr/bin/env python3
"""Composition V2 join three stock pairs, ten alternate partitions and nineteen studies."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

import qualify_research_v2 as native
import replay_research_v2 as research


def require(condition, message):
    if not condition:
        raise ValueError(message)


def regular(path):
    require(path.is_file() and not path.is_symlink(), "Missing regular retained research artifact")
    return path.read_bytes()


def identity(value, width=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(width) + "}", value) is not None


def validate_native(report, scope, head, tree, catalog):
    rows = native.rows_for(catalog, scope)
    require(report.get("schema") == native.SCHEMA + "_REPEAT" and report.get("scope") == scope
            and report.get("head") == head and report.get("tree") == tree,
            "Native research source/scope/schema differs")
    require(report.get("roots") == rows and report.get("root_denominator") == len(rows)
            and report.get("unit_denominator") == 0, "Native research theorem census differs")
    require(report.get("repeat") == "PASS_INDEPENDENT_DEPENDENCY_REBUILD"
            and report.get("runtime_authentication") == "PASS_BOTH",
            "Native research pair lacks complete scoped qualification")
    if scope in native.SCOPES:
        require(report.get("qualification") == "PASS_STOCK_TYPE_AXIOM_CLOSURE_RUNTIME_ONLY"
                and report.get("alternate_campaign") == "REQUIRES_ALL_SEPARATE_PARTITIONS",
                "Research stock receipt cannot replace the independent checker campaign")
    else:
        require(report.get("alternate") == "PASS_BOTH"
                and report.get("qualification") == "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION",
                "Research partition lacks both full independent checker gates")
    require(report.get("proof_acceptance") is False and report.get("supplier_promotions") == 0,
            "Native research receipt attempts admission")
    inputs = report.get("input_receipts")
    require(isinstance(inputs, list) and len(inputs) == len(set(inputs)) == 2
            and all(identity(item) for item in inputs), "Native research needs two distinct input receipts")


def validate_finite(report, study, head, tree, manifest_sha256):
    require(report.get("schema") == research.SCHEMA and report.get("study") == study
            and report.get("head") == head and report.get("tree") == tree
            and report.get("research_head") == native.RESEARCH,
            "Finite research source/study/schema differs")
    count = research.GROUPS[study.removeprefix("finite-")] if study.startswith("finite-") else None
    require(report.get("engine_commit") == research.engine_for(study)
            and report.get("engine_tree") == research.ENGINE_TREES.get(research.engine_for(study))
            and report.get("payload_manifest_sha256") == manifest_sha256
            and report.get("finite_program_count") == count
            and report.get("status") == "PASS_FINITE_REPLAY_ONLY",
            "Finite research engine, census or completion differs")
    require(all(report.get(key) is False for key in
                ("proof_acceptance", "canonical_admission", "independent_approval"))
            and all(report.get(key) == "OPEN" for key in ("RH", "C1", "Step4")),
            "Finite research attempts mathematical admission")
    require(identity(report.get("commands_sha256")), "Missing retained finite execution identity")
    execution = report.get("execution")
    require(isinstance(execution, dict)
            and set(execution) == {"repository", "output", "engine", "python"}
            and all(isinstance(execution[key], str) and Path(execution[key]).is_absolute()
                    for key in ("repository", "output", "python")),
            "Finite execution paths differ")
    if report["engine_commit"] is None:
        require(execution["engine"] is None, "Unexpected finite-group engine")
    else:
        require(isinstance(execution["engine"], str) and Path(execution["engine"]).is_absolute(),
                "Missing finite research engine path")


def finite_bundle(directory, receipt):
    commands_raw = regular(directory / "commands.json")
    require(sha256(commands_raw).hexdigest() == receipt["commands_sha256"],
            "Finite execution record changed")
    commands = native.read(commands_raw)
    require(isinstance(commands, list) and [row.get("label") for row in commands] ==
            ["inventory-before", "replay", "inventory-after"], "Finite execution stage census differs")
    for row in commands:
        log = row.get("log")
        require(isinstance(log, str) and Path(log).name == log and row.get("exit_code") == 0
                and identity(row.get("sha256")), "Finite execution is incomplete or has an invalid log")
        require(sha256(regular(directory / log)).hexdigest() == row["sha256"],
                "Finite execution log changed")
    execution = receipt["execution"]
    package = Path(execution["repository"]) / research.PAYLOAD
    for row in (commands[0], commands[-1]):
        require(row.get("command") == [execution["python"], "-IB", "check.py", "--inventory-only"]
                and row.get("cwd") == str(package),
                "Finite execution omitted source inventory authentication")
    engine = Path(execution["engine"]) if execution["engine"] is not None else None
    cwd, command = research.command_for(receipt["study"], package, engine,
                                        Path(execution["output"]), execution["python"])
    require(commands[1].get("command") == command and commands[1].get("cwd") == str(cwd),
            "Finite execution used a different program, engine, output or replay mode")


def aggregate(repo, root, output, run, attempt, stock_jobs, alternate_jobs, research_jobs):
    require(stock_jobs == alternate_jobs == research_jobs == "success",
            "One or more required research jobs did not succeed")
    require(run.isdecimal() and attempt.isdecimal() and int(run) > 0 and int(attempt) > 0,
            "Invalid research workflow run or attempt")
    repo, root, output = repo.resolve(), root.resolve(), output.resolve()
    require(not output.exists() and output != repo and repo not in output.parents,
            "Research aggregate output must be new and outside source")
    head = native.git(repo, "rev-parse", "HEAD").decode().strip()
    tree = native.git(repo, "rev-parse", "HEAD^{tree}").decode().strip()
    catalog = native.load_catalog()
    manifest = sha256((repo / research.PAYLOAD / "SHA256SUMS").read_bytes()).hexdigest()
    expected = {**{f"composition-v2-native-repeat-{scope}-{run}-{attempt}": ("native", scope)
                  for scope in native.EXECUTION_SCOPES},
                **{f"composition-v2-research-{study}-{run}-{attempt}": ("research", study)
                   for study in research.STUDIES}}
    require(root.is_dir() and not root.is_symlink()
            and {p.name for p in root.iterdir()} == set(expected),
            "Missing or unexpected current-attempt research artifacts")
    digests = {}
    for folder, (lane, scope) in expected.items():
        directory = root / folder
        require(directory.is_dir() and not directory.is_symlink(), "Invalid research artifact directory")
        name = ("native-stock-gate.json" if scope in native.SCOPES else "native-full-gate.json") \
            if lane == "native" else "receipt.json"
        raw = regular(directory / name)
        report = native.read(raw)
        if lane == "native":
            require({p.name for p in directory.iterdir()} == {name}, "Unexpected native comparison files")
            validate_native(report, scope, head, tree, catalog)
        else:
            validate_finite(report, scope, head, tree, manifest)
            finite_bundle(directory, report)
        digests[folder] = sha256(raw).hexdigest()
    result = {"schema": "PR340_RESEARCH_QUALIFICATION_JOIN_V2", "head": head, "tree": tree,
              "run_id": run, "run_attempt": attempt, "stock_pairs": 3,
              "alternate_partition_pairs": 10, "native_roots": 49,
              "finite_studies": 19, "parent_finite_programs": 54,
              "catalog_sha256": native.CATALOG_SHA256, "payload_manifest_sha256": manifest,
              "input_receipt_sha256": digests,
              "status": "PASS_SCOPED_SUPPORT_AND_FINITE_RESEARCH_ONLY",
              "proof_acceptance": False, "canonical_admission": False, "independent_approval": False,
              "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
              "remaining": ["Combined canonical regeneration and independent validation are separate.",
                            "Original PR333 full qualification is required on the same combined head.",
                            "Analytic and cofinal mathematical suppliers remain open."]}
    output.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True, indent=2))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--stock-jobs", required=True)
    parser.add_argument("--alternate-jobs", required=True)
    parser.add_argument("--research-jobs", required=True)
    args = parser.parse_args()
    aggregate(args.repo, args.root, args.out, args.run_id, args.attempt,
              args.stock_jobs, args.alternate_jobs, args.research_jobs)


if __name__ == "__main__":
    main()

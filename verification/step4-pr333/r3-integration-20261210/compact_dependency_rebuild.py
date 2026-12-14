#!/usr/bin/env python3
"""Use the existing compact bootstrap and Lake build from clean package sources."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "r2-integration-20261210"))
import qualify as gate

NAME = "compact-dependency-rebuild.json"
BUILD = ["lake", "build", "+Mathlib"]
ARCHIVE = "packages.tar.zst"
TRANSFER = "compact-dependency-transfer.json"


def receipt(q, path):
    p = Path(path)
    return q.sha(p), json.loads(p.read_bytes())


def inventory(stage, packages):
    root = stage / ".lake/packages"
    return {
        p.relative_to(root).as_posix(): gate.sha(p)
        for name in sorted(packages)
        for p in sorted((root / name / ".lake/build").rglob("*.olean*")) if p.is_file()
    }


def rebuild(repo, head, stage, packages, runtime, out):
    ident = gate.identity(repo, head)
    gate.require(not out.exists() and out != stage and stage not in out.parents,
                 "fresh external compact dependency-rebuild evidence required")
    gate.require(os.environ.get("LAKE_ARTIFACT_CACHE") == "false",
                 "compact dependency replay requires the explicit no-artifact-cache environment")
    package_hash, package = receipt(gate, packages)
    gate.require(package["schema"] == "PR333_PRIVATE_PACKAGE_PREPARATION_V1"
                 and package["source_status"] == "EXACT_PINNED_REVISIONS"
                 and package["objects"] == "ABSENT_FOR_REBUILD"
                 and package["proof_acceptance"] is False, "source-only compact package receipt required")
    gate.require(package["manifest_sha256"] == gate.sha(stage / "lake-manifest.json"),
                 "dependency receipt manifest differs")
    package_root = stage / ".lake/packages"
    pins = {}
    for row in package["packages"]:
        desired = package_root / row["name"]
        gate.require(desired.is_dir() and not desired.is_symlink() and desired.resolve().is_relative_to(stage),
                     "expected a private compact package checkout")
        gate.require(not any(desired.rglob("*.olean*")), "inherited object in a compact dependency")
        gate.require(gate.git(desired, "rev-parse", "HEAD").decode().strip() == row["commit"]
                     and gate.git(desired, "rev-parse", "HEAD^{tree}").decode().strip() == row["tree"],
                     "compact dependency source pin differs")
        pins[row["name"]] = row["commit"]
    gate.require(not any((stage / ".lake/build").rglob("*.olean*")), "inherited compact project objects")
    out.mkdir(parents=True)
    commands = gate.Commands(stage, out)
    before = gate.environment(stage, commands)
    gate.require(before["packages"] == pins, "compact dependency package census differs")
    auth = gate.validate_runtime(runtime, before["compiler_file"])
    gate.save(out / "dependency-before-build.json", {
        **ident, "package_receipt_sha256": package_hash, "packages": package["packages"],
        "preexisting_objects": 0, "proof_acceptance": False,
    })
    commands.run("dependency-build", BUILD)
    gate.require(not any((stage / ".lake/build").rglob("*.olean*")),
                 "compact dependency rebuild produced project objects")
    for row in package["packages"]:
        desired = package_root / row["name"]
        gate.require(gate.git(desired, "rev-parse", "HEAD").decode().strip() == row["commit"]
                     and not gate.git(desired, "diff", "--name-only", "HEAD").strip(),
                     "compact dependency source changed during rebuild")
    objects = inventory(stage, pins)
    gate.require("mathlib/.lake/build/lib/lean/Mathlib.olean" in objects,
                 "fresh Mathlib object missing from private compact stage")
    gate.require(gate.validate_runtime(runtime, before["compiler_file"]) == auth,
                 "compact dependency compiler runtime changed")
    gate.save(out / NAME, {**ident, "schema": "PR333_COMPACT_CLEAN_DEPENDENCY_REBUILD_V1",
        "package_receipt_sha256": package_hash, "compiler_sha256": before["compiler_file"]["sha256"],
        "runtime_receipt_sha256": auth["receipt_sha256"], "runtime_members_sha256": auth["members_sha256"],
        "build_command_sha256": gate.sha(out / "dependency-build.command.json"),
        "clean_input_sha256": gate.sha(out / "dependency-before-build.json"),
        "source_pins": pins, "objects": objects, "proof_acceptance": False})


def verify_artifact(head, tree, out):
    data = json.loads((out / NAME).read_bytes())
    gate.require(data["schema"] == "PR333_COMPACT_CLEAN_DEPENDENCY_REBUILD_V1"
                 and data["head"] == head and data["tree"] == tree
                 and data["proof_acceptance"] is False, "wrong compact dependency-rebuild identity")
    gate.require(gate.sha(out / "dependency-before-build.json") == data["clean_input_sha256"]
                 and gate.sha(out / "dependency-build.command.json") == data["build_command_sha256"],
                 "compact dependency-rebuild input or command receipt changed")
    before = json.loads((out / "dependency-before-build.json").read_bytes())
    gate.require(before["preexisting_objects"] == 0 and before["head"] == head and before["tree"] == tree
                 and {p["name"]: p["commit"] for p in before["packages"]} == data["source_pins"],
                 "compact dependency clean-source proof differs")
    c = json.loads((out / "dependency-build.command.json").read_bytes())
    log = out / "dependency-build.log"
    gate.require(c["argv"] == BUILD and c["exit_code"] == 0 and c["log"] == log.name
                 and c["sha256"] == gate.sha(log), "compact dependency clean rebuild did not finish")
    gate.require("mathlib/.lake/build/lib/lean/Mathlib.olean" in data["objects"],
                 "missing independently rebuilt Mathlib object")
    return data


def pack(repo, head, stage, evidence, out):
    ident = gate.identity(repo, head)
    gate.require(not out.exists() and out != stage and stage not in out.parents,
                 "fresh external compact dependency-transfer directory required")
    data = verify_artifact(head, ident["tree"], evidence)
    gate.require(inventory(stage, data["source_pins"]) == data["objects"],
                 "rebuilt compact dependency objects changed before transfer")
    out.mkdir(parents=True)
    archive = out / ARCHIVE
    subprocess.run(["tar", "--zstd", "-cf", archive, "-C", stage, ".lake/packages"], check=True)
    gate.save(evidence / TRANSFER, {**ident, "schema": "PR333_COMPACT_DEPENDENCY_TRANSFER_V1",
        "build_evidence_sha256": gate.sha(evidence / NAME), "archive_sha256": gate.sha(archive),
        "archive_bytes": archive.stat().st_size, "proof_acceptance": False})


def verify_transfer(head, tree, evidence):
    data = verify_artifact(head, tree, evidence)
    binding = json.loads((evidence / TRANSFER).read_bytes())
    gate.require(binding["schema"] == "PR333_COMPACT_DEPENDENCY_TRANSFER_V1"
                 and binding["head"] == head and binding["tree"] == tree
                 and binding["build_evidence_sha256"] == gate.sha(evidence / NAME)
                 and re.fullmatch(r"[0-9a-f]{64}", binding["archive_sha256"])
                 and binding["archive_bytes"] > 0 and binding["proof_acceptance"] is False,
                 "compact dependency transfer differs from authenticated clean preparation")
    return data, binding


def restore(repo, head, stage, evidence, archive, runtime, archive_sha256, out):
    ident = gate.identity(repo, head)
    gate.require(not out.exists() and out != stage and stage not in out.parents,
                 "fresh external compact cache-reuse evidence required")
    data, binding = verify_transfer(head, ident["tree"], evidence)
    gate.require(archive.is_file() and not archive.is_symlink() and archive.stat().st_size == binding["archive_bytes"]
                 and gate.sha(archive) == binding["archive_sha256"] == archive_sha256,
                 "compact dependency transfer failed exact artifact authentication")
    gate.require(not (stage / ".lake/packages").exists()
                 and not any((stage / ".lake/build").rglob("*.olean*")),
                 "compact cache-reuse stage has inherited objects")
    subprocess.run(["tar", "--zstd", "-xf", archive, "-C", stage, "--no-same-owner"], check=True)
    commands = out / "reuse-commands"
    commands.mkdir(parents=True)
    session = gate.environment(stage, gate.Commands(stage, commands))
    auth = gate.validate_runtime(runtime, session["compiler_file"])
    gate.require(session["packages"] == data["source_pins"]
                 and session["compiler_file"]["sha256"] == data["compiler_sha256"]
                 and auth["members_sha256"] == data["runtime_members_sha256"],
                 "compact cache-reuse receipt pins a different runtime or package source")
    gate.require(inventory(stage, data["source_pins"]) == data["objects"],
                 "compact cache-reuse object inventory differs")
    gate.save(out / "compact-dependency-reuse.json", {**ident,
        "schema": "PR333_COMPACT_DEPENDENCY_REUSE_V1", "transfer_sha256": gate.sha(evidence / TRANSFER),
        "archive_sha256": archive_sha256, "source_pins": data["source_pins"],
        "compiler_sha256": data["compiler_sha256"], "runtime_receipt_sha256": auth["receipt_sha256"],
        "runtime_members_sha256": auth["members_sha256"],
        "object_count": len(data["objects"]), "proof_acceptance": False})


def verify_reuse(head, tree, evidence, runtime):
    data, binding = verify_transfer(head, tree, evidence)
    item = json.loads((evidence / "compact-dependency-reuse.json").read_bytes())
    gate.require(item == {"schema": "PR333_COMPACT_DEPENDENCY_REUSE_V1", "head": head, "tree": tree,
                 "transfer_sha256": gate.sha(evidence / TRANSFER), "archive_sha256": binding["archive_sha256"],
                 "source_pins": data["source_pins"], "compiler_sha256": data["compiler_sha256"],
                 "runtime_receipt_sha256": runtime["receipt_sha256"],
                 "runtime_members_sha256": data["runtime_members_sha256"], "object_count": len(data["objects"]),
                 "proof_acceptance": False}, "compact dependency reuse does not match the clean build receipt")
    gate.require(runtime["members_sha256"] == data["runtime_members_sha256"],
                 "proof runtime members differ from the compact clean dependency build")
    return data


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("build", "pack", "restore"))
    parser.add_argument("--head", required=True)
    parser.add_argument("--stage", type=Path, required=True)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--runtime", type=Path)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--archive-sha256")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    stage, out = args.stage.resolve(), args.out.resolve()
    if args.phase == "build":
        gate.require(args.packages and args.runtime, "build requires package and runtime receipts")
        rebuild(REPO, args.head, stage, args.packages.resolve(), args.runtime.resolve(), out)
    elif args.phase == "pack":
        gate.require(args.evidence, "pack requires clean dependency build evidence")
        pack(REPO, args.head, stage, args.evidence.resolve(), out)
    else:
        gate.require(args.evidence and args.archive and args.runtime and args.archive_sha256,
                     "restore requires clean build evidence, exact archive binding and runtime")
        restore(REPO, args.head, stage, args.evidence.resolve(), args.archive.resolve(),
                args.runtime.resolve(), args.archive_sha256, out)


if __name__ == "__main__":
    main()

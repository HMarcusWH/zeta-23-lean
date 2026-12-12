#!/usr/bin/env python3
"""Verify and compare the delivered S3 scope on the composed successor."""

import argparse
import json
from pathlib import Path, PurePosixPath
import sys
from types import SimpleNamespace

import compact_dependency_rebuild as dependencies
from supplemental import REPO, S3, load, registry

gate = dependencies.gate
DISPOSITION = {"proof_acceptance": False, "independent_supplier_admitted": False}
SCOPES = {"direct4": "s3-original-direct4", "actual7": "s3-actual-physical7"}
RAW = "r3-s3-successor-evidence.json"


def files(root, paths):
    results = {}
    for path in paths:
        relative = PurePosixPath(path)
        gate.require(not relative.is_absolute() and ".." not in relative.parts and "\\" not in path,
                     "invalid relative S3 proof file")
        target = root / relative
        gate.require(target.resolve().is_relative_to(root.resolve()) and target.is_file() and not target.is_symlink(),
                     "missing regular S3 proof evidence: " + path)
        results[path] = gate.sha(target)
    return results


def record(args):
    direct = load("r3_successor_direct4", S3 / "direct4_qualify.py")
    actual = load("r3_successor_actual7", S3 / "actual7_qualify.py")
    origin = load("r3_successor_origin87", S3 / "origin87_qualify.py")
    kernel = load("r3_successor_s3_kernel", S3 / "kernel_qualify.py")
    ident = gate.identity(args.repo, args.head)
    _, _, rows = registry(args.repo, "r3-s3-actual7")
    direct.verify_closure(args.repo, args.head, args.stage, args.out / "direct4")
    _, _, direct_stock, direct_context = direct.verify_stock(args.repo, args.head, args.stage, args.out / "direct4")
    actual.verify_closure(args.repo, args.head, args.stage, args.out / "actual7")
    _, actual_stock, actual_context = actual.verify_stock(args.repo, args.head, args.stage, args.out / "actual7")
    actual_roots = {(r["root"], r["expected"], r["module"]) for r in actual_context["roots"]}
    gate.require(actual_roots == {(r["root"], r["expected"], r["module"]) for r in rows},
                 "delivered S3 actual root registry differs from the central route")
    origin_record = origin.verify(SimpleNamespace(
        repo=args.repo, head=args.head, stage=args.stage, direct_out=args.out / "direct4",
        out=args.out / "origin87"))
    core = {}
    retained = {}
    for name, stock, context in (("direct4", direct_stock, direct_context),
                                 ("actual7", actual_stock, actual_context)):
        evidence = args.out / name
        kernels = args.out / (name + "-kernels")
        route = SimpleNamespace(repo=args.repo, head=args.head, scope=SCOPES[name],
                                stage=args.stage, evidence=evidence, out=kernels)
        q, binding, _ = kernel.route_context(route)
        kernel.verify_fresh_bound(q, route, binding)
        kernel.verify_alternate_bound(q, route, binding)
        names = [name + "-stock.json", name + "-closure.json", "context.json",
                 "stage-source.json", name + "-closure.jsonl", *stock["retained_objects"]]
        retained.update({name + "/" + key: val for key, val in files(evidence, names).items()})
        kernel_paths = ["fresh-kernel.json", "fresh-stock-kernel.log",
                        "fresh-stock-kernel.command.json", "alternate-kernel.json",
                        *(module + ".ndjson.gz" for module in kernel.MODULES)]
        retained.update({name + "-kernels/" + key: val for key, val in files(kernels, kernel_paths).items()})
        core[name] = {
            "roots": context["roots"], "axioms": stock["axioms"],
            "retained_objects": stock["retained_objects"],
            "project_source_sha256": stock["project_source_sha256"],
            "project_object_sha256": stock["project_object_sha256"],
            "closure_sha256": gate.sha(evidence / (name + "-closure.jsonl")),
        }
    core["origin87"] = {
        "origins_sha256": gate.sha(args.out / "origin87/origins.json"),
        "additional_objects": origin_record["additional_objects"],
    }
    retained.update({("origin87/" + key): val for key, val in
                     files(args.out / "origin87", ["origin87.json", "origins.json",
                                                   *origin_record["retained_objects"]]).items()})
    directory = args.out / "dependency-rebuild"
    rebuild = dependencies.verify_reuse(args.head, ident["tree"], directory, actual_stock["runtime"])
    gate.require(rebuild["compiler_sha256"] == actual_stock["environment"]["compiler_file"]["sha256"]
                 and rebuild["source_pins"] == actual_stock["environment"]["packages"],
                 "S3 proofs used different dependency pins or compiler from the clean rebuild")
    gate.save(args.out / RAW, {**ident, **DISPOSITION, "schema": "PR333_R3_S3_SUCCESSOR_RAW_V1",
                              "repeat": args.repeat, "route": "DELIVERED_S3_ACTUAL7",
                              "clean_rebuild_sha256": gate.sha(directory / dependencies.NAME),
                              "dependency_reuse_sha256": gate.sha(directory / "compact-dependency-reuse.json"),
                              "raw_identities": core, "retained_files": retained})


def compare(args):
    ident = gate.identity(args.repo, args.head)
    gate.require(args.first != args.second, "S3 repeats must be distinct")
    readbacks = []
    builds = []
    for label, root in (("a", args.first), ("b", args.second)):
        item = json.loads((root / RAW).read_bytes())
        gate.require(item["schema"] == "PR333_R3_S3_SUCCESSOR_RAW_V1" and item["repeat"] == label
                     and all(item[key] == value for key, value in (ident | DISPOSITION).items()),
                     "round 3 S3 raw artifact scope differs")
        gate.require(files(root, item["retained_files"]) == item["retained_files"],
                     "S3 repeat retained evidence changed")
        directory = root / "dependency-rebuild"
        actual = json.loads((root / "actual7/actual7-stock.json").read_bytes())
        dependencies.verify_reuse(args.head, ident["tree"], directory, actual["runtime"])
        builds.append(gate.sha(directory / dependencies.NAME))
        gate.require(item["clean_rebuild_sha256"] == builds[-1]
                     and item["dependency_reuse_sha256"] == gate.sha(directory / "compact-dependency-reuse.json"),
                     "S3 repeat dependency preparation bindings changed")
        readbacks.append(item["raw_identities"])
    gate.require(builds[0] == builds[1], "S3 repeats use different clean compact preparations")
    gate.require(readbacks[0] == readbacks[1], "raw S3 scope source/object/closure repeat differs")
    gate.save(args.out, {**ident, **DISPOSITION, "schema": "PR333_R3_S3_SUCCESSOR_REPEAT_V1",
                         "status": "PASS_DELIVERED_S3_RAW_TWO_PASS_COMPARISON",
                         "clean_rebuild_sha256": builds[0],
                         "first_sha256": gate.sha(args.first / RAW), "second_sha256": gate.sha(args.second / RAW)})


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("record", "compare"))
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--head", required=True)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--repeat", choices=("a", "b"))
    parser.add_argument("--first", type=Path)
    parser.add_argument("--second", type=Path)
    args = parser.parse_args(argv)
    for key in ("repo", "stage", "out", "first", "second"):
        if getattr(args, key) is not None:
            setattr(args, key, getattr(args, key).resolve())
    if args.phase == "record":
        gate.require(args.stage and args.repeat, "S3 record requires the live compiled stage and repeat name")
        record(args)
    else:
        gate.require(args.first and args.second, "S3 comparison requires both archived repeats")
        compare(args)


if __name__ == "__main__":
    main()

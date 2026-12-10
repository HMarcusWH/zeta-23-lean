#!/usr/bin/env python3
"""Fresh stock replay and unchanged alternate kernels for two fixed S3 scopes.

This narrow adapter does not replace stock/closure drivers, modify a registry,
certify independent dependency rebuilding, or admit an original supplier.
Install and commit it at ADAPTER_REL before execution. The seven-root scope
remains a separately proposed supplemental scope.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from contextlib import contextmanager

BASE = "9f62bf89b4e86adcdfea155c2322859bed000bdd"
ROOT_REL = "verification/step4-pr333/r3-s3-followup-20261210/"
ADAPTER_REL = ROOT_REL + "kernel_qualify.py"
Q_REL = "verification/step4-pr333/r2-integration-20261210/qualify.py"
Q_SHA = "b5ec797ad55fa7a1848ff9b6a32e32e7f0380851632b998af1dd0d5d0d9d04c7"
PREFLIGHT_REL = "verification/opica-native-terminal/checker-preflight.sh"
UNCHANGED = (Q_REL, PREFLIGHT_REL,
             "verification/step4-pr333/qualify_shared_alternate.py")
SCOPES = {
    "s3-original-direct4": {
        "driver": "direct4_qualify.py", "consumer": "R3DirectProbe.Check", "count": 4,
        "stock": "direct4-stock.json", "closure": "direct4-closure.json",
        "graph": "direct4-closure.jsonl"},
    "s3-actual-physical7": {
        "driver": "actual7_qualify.py", "consumer": "R3RankPhysicalProbe.Check", "count": 7,
        "stock": "actual7-stock.json", "closure": "actual7-closure.json",
        "graph": "actual7-closure.jsonl"},
}
MODULES = ("R2AlternateChallenge", "R2AlternateSolution", "R2AlternateInvalid")
TOOLS = ("lake", "lean", "leanchecker", "leanexport", "nanoda_bin")
PREFLIGHT_FILES = {
    "checker-runner.log", "checker-tools.sha256", "checker-environment.json",
    "userns-probe.log", "bwrap-probe.log", "preflight-tools.sha256",
    "preflight-build.log", "preflight-stock.log", "preflight-fresh.log",
    "preflight-clean.log", "preflight-forbidden-build.log", "preflight-forbidden.log",
    "preflight-forbidden-exit.txt", "checker-preflight-pass.txt",
}
DISPOSITION = {
    "proof_acceptance": False, "full_qualification": False,
    "independent_supplier_admitted": False, "original_unit_discharge": [],
    "independent_dependency_rebuild": "NOT_PERFORMED",
}


def require(ok, message):
    if not ok:
        raise ValueError("S3_KERNEL_ADAPTER: " + message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique_object)


def encoded(record):
    return (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()


def save(path, record):
    with Path(path).open("xb") as stream:
        stream.write(encoded(record))


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def authenticated_source(repo, head, relative, unchanged=False):
    path = repo / relative
    content = git(repo, "show", head + ":" + relative)
    require(path.is_file() and not path.is_symlink() and path.read_bytes() == content,
            "live/committed helper differs: " + relative)
    if unchanged:
        require(content == git(repo, "show", BASE + ":" + relative),
                "unchanged checker helper differs: " + relative)
    return sha(path)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def files(root):
    result = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "unexpected evidence symlink: " + str(path))
        if path.is_file():
            result[path.relative_to(root).as_posix()] = {"sha256": sha(path), "bytes": path.stat().st_size}
    return result


def route_context(args):
    """Re-execute both prerequisite verifiers; no caller-supplied root list."""
    require(args.scope in SCOPES, "unsupported scope")
    spec = SCOPES[args.scope]
    require(Path(__file__).resolve() == (args.repo / ADAPTER_REL).resolve(),
            "install and commit the adapter in the authenticated checkout first")
    helpers = {relative: authenticated_source(args.repo, args.head, relative, True)
               for relative in UNCHANGED}
    require(helpers[Q_REL] == Q_SHA, "unchanged R2 qualifier digest differs")
    for relative in (ADAPTER_REL, ROOT_REL + spec["driver"], ROOT_REL + "narrow_s3_policy.py"):
        helpers[relative] = authenticated_source(args.repo, args.head, relative)
    sys.path.insert(0, str(args.repo / ROOT_REL))
    driver = load("s3_kernel_prerequisite_" + args.scope.replace("-", "_"),
                  args.repo / ROOT_REL / spec["driver"])
    require(driver.SCOPE == args.scope and driver.CONSUMER == spec["consumer"],
            "prerequisite scope/consumer differs")
    verified = driver.verify_stock(args.repo, args.head, args.stage, args.evidence)
    if args.scope == "s3-original-direct4":
        q, _, stock, context = verified
    else:
        q, stock, context = verified
        require((driver.STOCK_FILE, driver.CLOSURE_FILE, driver.GRAPH_FILE) ==
                (spec["stock"], spec["closure"], spec["graph"]), "actual7 receipt names differ")
    closure = driver.verify_closure(args.repo, args.head, args.stage, args.evidence)
    require(context["head"] == args.head and context["scope"] == args.scope,
            "prerequisite source identity differs")
    rows = context["roots"]
    require(len(rows) == spec["count"] and len({r["root"] for r in rows}) == len(rows),
            "fixed root population differs")
    for row in rows:
        require(all(isinstance(row[k], str) and q.probes.NAME.fullmatch(row[k])
                    for k in ("root", "module", "fixture_module", "expected")),
                "invalid fixed root row")
    require(stock["proof_acceptance"] is False and stock["full_qualification"] is False
            and closure["proof_acceptance"] is False and closure["full_qualification"] is False,
            "prerequisite disposition was promoted")
    object_root = args.evidence / "objects"
    require((object_root / q.module_path(spec["consumer"]).with_suffix(".olean")).is_file(),
            "missing authenticated consumer object")
    receipts = [spec["stock"], spec["closure"], spec["graph"], "context.json", "stage-source.json",
                "runtime-receipt.json", "runtime-members.jsonl"]
    binding = {
        "head": context["head"], "tree": context["tree"], "scope": args.scope,
        "stage": str(args.stage), "evidence": str(args.evidence),
        "roots": rows, "consumer": spec["consumer"], "helpers": helpers,
        "prerequisites": {name: sha(args.evidence / name) for name in receipts},
        "prerequisite_objects": files(object_root),
        "cached_dependency_status": stock["environment"]["dependency_objects"],
    }
    runtime = read(args.evidence / "runtime-receipt.json")
    toolbin = Path(runtime["installed_root"]).resolve() / "bin"
    tools = {}
    for name in TOOLS:
        path = toolbin / name
        require(path.is_file() and os.access(path, os.X_OK), "missing authenticated tool: " + name)
        tools[name] = {"path": str(path.resolve()), "sha256": sha(path)}
    binding["tools"] = tools
    return q, binding, toolbin


@contextmanager
def execution_environment(toolbin, alternate=False):
    require(not os.environ.get("LEAN_PATH"), "unset inherited LEAN_PATH")
    previous = {key: os.environ.get(key) for key in ("PATH", "COMPARATOR_BWRAP")}
    os.environ["PATH"] = str(toolbin) + os.pathsep + (previous["PATH"] or "")
    if alternate:
        os.environ["COMPARATOR_BWRAP"] = "/usr/bin/bwrap"
    try:
        yield
    finally:
        for key, value in previous.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


def verify_command(q, args, tag, digest, argv, kernel_reject=False):
    path = args.out / (tag + ".command.json")
    require(sha(path) == digest, "command record changed: " + tag)
    command = read(path)
    require(set(command) == {"argv", "cwd", "exit_code", "log", "sha256", "rejection_marker", "kernel_rejection"},
            "command record field population differs: " + tag)
    require(command["argv"] == [str(x) for x in argv] and command["cwd"] == str(args.stage)
            and command["log"] == tag + ".log" and command["rejection_marker"] is None
            and command["kernel_rejection"] is kernel_reject and type(command["exit_code"]) is int,
            "command argv/cwd/rejection policy differs: " + tag)
    log = args.out / command["log"]
    require(not log.is_symlink() and sha(log) == command["sha256"], "command log changed: " + tag)
    text = log.read_text(errors="replace")
    q.check_command_result(command["exit_code"], text, kernel_reject=kernel_reject)
    return text


def fresh_argv(args, binding):
    return ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanchecker --fresh --verbose "$@"',
            "_", args.evidence / "objects", binding["consumer"]]


def fresh_record(args, binding):
    return {"schema": "S3_FIXED_SCOPE_FRESH_KERNEL_V1", "status": "PASS_FRESH_STOCK_KERNEL_REPLAY",
            "binding": binding, "command_sha256": sha(args.out / "fresh-stock-kernel.command.json"),
            "semantics": "ALL_IMPORTED_AND_DEFINED_CONSTANTS_REPLAYED_IN_EMPTY_STOCK_KERNEL_ENVIRONMENT",
            **DISPOSITION}


def check_fresh_log(text, binding):
    marker = "replaying " + binding["consumer"] + " with --fresh"
    require(text.splitlines().count(marker) == 1, "fresh target replay marker missing or repeated")


def verify_fresh_bound(q, args, binding):
    record = read(args.out / "fresh-kernel.json")
    require(record == fresh_record(args, binding), "fresh kernel source/receipt binding differs")
    text = verify_command(q, args, "fresh-stock-kernel", record["command_sha256"], fresh_argv(args, binding))
    check_fresh_log(text, binding)
    return record


def fresh(args):
    q, before, toolbin = route_context(args)
    require(not args.out.exists(), "fresh external adapter output required")
    args.out.mkdir(parents=True)
    with execution_environment(toolbin):
        text = q.Commands(args.stage, args.out).run("fresh-stock-kernel", fresh_argv(args, before))
        check_fresh_log(text, before)
    verify_command(q, args, "fresh-stock-kernel", sha(args.out / "fresh-stock-kernel.command.json"), fresh_argv(args, before))
    _, after, _ = route_context(args)
    require(before == after, "source/object/closure/tool state changed during fresh replay")
    save(args.out / "fresh-kernel.json", fresh_record(args, after))
    verify_fresh_bound(q, args, after)


def wrapper_source(q, rows, module):
    require(module in MODULES, "unexpected alternate module")
    return q.alternate_wrapper(rows, module == "R2AlternateSolution").encode()


def alternate_plan(q, args, binding):
    objects = args.out / "objects"
    search = str(objects) + os.pathsep + str(args.evidence / "objects")
    plan = {"alternate-preflight": ["bash", args.repo / PREFLIGHT_REL, args.out / "checker-preflight"]}
    aliases = ["r2_check_" + str(i) for i in range(len(binding["roots"]))]
    for module in MODULES:
        path = objects / (module + ".lean")
        plan[module + "-build"] = q.lean(search, "-j1", "--root=" + str(objects), "-o", path.with_suffix(".olean"), path)
        plan[module + "-export"] = ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; export_path="$2"; shift 2; set -C; exec leanexport "$@" > "$export_path"',
            "_", search, args.out / "raw" / (module + ".ndjson"), module, "--", *aliases, *q.PRIMITIVES]
    challenge = "--challenge-from-export=" + str(args.out / "raw/R2AlternateChallenge.ndjson")
    plan["independent-kernels"] = ["lake", "comparator", "--config", args.out / "comparator.json", challenge,
        "--solution-from-export=" + str(args.out / "raw/R2AlternateSolution.ndjson")]
    plan["invalid-export-rejection"] = ["lake", "comparator", "--config", args.out / "comparator-invalid.json", challenge,
        "--solution-from-export=" + str(args.out / "raw/R2AlternateInvalid.ndjson")]
    return plan


def stream_identity(stream):
    digest, size = hashlib.sha256(), 0
    while chunk := stream.read(1024 * 1024):
        digest.update(chunk)
        size += len(chunk)
    return {"sha256": digest.hexdigest(), "bytes": size}


def archive_identity(path):
    require(path.is_file() and not path.is_symlink(), "missing regular raw-export archive")
    with gzip.open(path, "rb") as stream:
        raw = stream_identity(stream)
    require(raw["bytes"] > 0, "empty proof export")
    return {"raw": raw, "archive_sha256": sha(path), "archive_bytes": path.stat().st_size}


def archive_export(raw, archive):
    require(raw.is_file() and not raw.is_symlink() and raw.stat().st_size > 0, "empty or absent proof export")
    with raw.open("rb") as source, archive.open("xb") as target:
        with gzip.GzipFile(filename="", mode="wb", fileobj=target, mtime=0) as compressed:
            shutil.copyfileobj(source, compressed, length=1024 * 1024)
    result = archive_identity(archive)
    require(result["raw"] == {"sha256": sha(raw), "bytes": raw.stat().st_size}, "raw/archive proof bytes differ")
    return result


def preflight_identity(args, binding):
    root = args.out / "checker-preflight"
    inventory = files(root)
    require(set(inventory) == PREFLIGHT_FILES, "preflight file population differs")
    require((root / "checker-preflight-pass.txt").read_text() == "NATIVE_CHECKER_PREFLIGHT_PASS\n",
            "real sandbox/checker preflight is missing")
    for filename, marker in (("bwrap-probe.log", "NATIVE_REAL_SANDBOX_PASS"),
                             ("preflight-stock.log", "STOCK_PREFLIGHT_PASS"),
                             ("preflight-fresh.log", "FRESH_PREFLIGHT_PASS")):
        require((root / filename).read_text().splitlines().count(marker) == 1,
                "missing/repeated preflight marker: " + marker)
    clean = (root / "preflight-clean.log").read_text()
    require("Running nanoda kernel on solution" in clean and "Your solution is okay!" in clean,
            "clean comparator preflight did not accept")
    invalid = (root / "preflight-forbidden.log").read_text()
    require((root / "preflight-forbidden-exit.txt").read_text() == "1\n"
            and "nativePreflightForbidden" in invalid and "axiom" in invalid.lower()
            and "Your solution is okay!" not in invalid, "preflight axiom rejection not reached")
    environment = read(root / "checker-environment.json")
    require(environment["nonroot"] is True, "preflight did not use a nonroot runner")
    expected_tools = {name: item["sha256"] for name, item in binding["tools"].items()}
    require(Path("/usr/bin/bwrap").is_file(), "live mandatory bubblewrap is unavailable")
    expected_tools["bwrap"] = sha(Path("/usr/bin/bwrap"))
    require(environment["tools"] == expected_tools, "preflight tool identity differs from authenticated tools")
    expected_list = "".join(f"{digest}  {name}\n" for name, digest in sorted(expected_tools.items()))
    require((root / "checker-tools.sha256").read_text() == expected_list
            and (root / "preflight-tools.sha256").read_text() == expected_list,
            "preflight tool manifests differ")
    return inventory


def verify_configs(q, out, rows):
    for filename, invalid in (("comparator.json", False), ("comparator-invalid.json", True)):
        require((out / filename).read_bytes() == encoded(q.alternate_config(rows, invalid=invalid)),
                "exact alternate config differs: " + filename)


def alternate_material(q, args, binding):
    rows = binding["roots"]
    verify_configs(q, args.out, rows)
    objects = args.out / "objects"
    for module in MODULES:
        require((objects / (module + ".lean")).read_bytes() == wrapper_source(q, rows, module),
                "wrapper differs from authoritative literal roots: " + module)
        require((objects / (module + ".olean")).is_file(), "missing alternate wrapper object")
    allowed_extensions = (".lean", ".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")
    object_files = files(objects)
    require(set(object_files) <= {m + extension for m in MODULES for extension in allowed_extensions},
            "unexpected alternate object/source population")
    exports = {module: archive_identity(args.out / (module + ".ndjson.gz")) for module in MODULES}
    for module, item in exports.items():
        raw = args.out / "raw" / (module + ".ndjson")
        if raw.exists():
            require(not raw.is_symlink() and {"sha256": sha(raw), "bytes": raw.stat().st_size} == item["raw"],
                    "live raw proof differs from archive")
    return {"objects": object_files, "exports": exports,
            "configs": {n: sha(args.out / n) for n in ("comparator.json", "comparator-invalid.json")},
            "preflight_files": preflight_identity(args, binding)}


def alternate_record(q, args, binding):
    plan = alternate_plan(q, args, binding)
    return {"schema": "S3_FIXED_SCOPE_ALTERNATE_KERNEL_V1", "status": "PASS_UNCHANGED_NANODA_DEFAULT_AND_AXIOM_CONTROL",
            "binding": binding, "fresh_kernel_sha256": sha(args.out / "fresh-kernel.json"),
            "commands": {tag: sha(args.out / (tag + ".command.json")) for tag in plan},
            "command_sequence": list(plan), "material": alternate_material(q, args, binding),
            "nanoda": "PASS", "default_kernel": "PASS", "preflight": "PASS",
            "invalid_export_control": "PASS", **DISPOSITION}


def verify_alternate_bound(q, args, binding):
    verify_fresh_bound(q, args, binding)
    record = read(args.out / "alternate-kernel.json")
    require(record == alternate_record(q, args, binding), "alternate source/material/receipt binding differs")
    for tag, argv in alternate_plan(q, args, binding).items():
        text = verify_command(q, args, tag, record["commands"][tag], argv,
                              kernel_reject=tag == "invalid-export-rejection")
        if tag == "independent-kernels":
            q.check_markers(text)
    return record


def alternate(args):
    q, before, toolbin = route_context(args)
    verify_fresh_bound(q, args, before)
    require(not (args.out / "alternate-kernel.json").exists(), "alternate output already exists")
    plan = alternate_plan(q, args, before)
    with execution_environment(toolbin, alternate=True):
        commands = q.Commands(args.stage, args.out)
        commands.run("alternate-preflight", plan["alternate-preflight"])
        preflight_identity(args, before)
        (args.out / "objects").mkdir()
        (args.out / "raw").mkdir()
        save(args.out / "comparator.json", q.alternate_config(before["roots"]))
        save(args.out / "comparator-invalid.json", q.alternate_config(before["roots"], invalid=True))
        for module in MODULES:
            with (args.out / "objects" / (module + ".lean")).open("xb") as stream:
                stream.write(wrapper_source(q, before["roots"], module))
            commands.run(module + "-build", plan[module + "-build"])
            commands.run(module + "-export", plan[module + "-export"])
            archive_export(args.out / "raw" / (module + ".ndjson"), args.out / (module + ".ndjson.gz"))
        text = commands.run("independent-kernels", plan["independent-kernels"])
        q.check_markers(text)
        commands.run("invalid-export-rejection", plan["invalid-export-rejection"], kernel_reject=True)
    _, after, _ = route_context(args)
    require(before == after, "source/object/closure/tool state changed during alternate checking")
    for tag, argv in plan.items():
        text = verify_command(q, args, tag, sha(args.out / (tag + ".command.json")), argv,
                              kernel_reject=tag == "invalid-export-rejection")
        if tag == "independent-kernels":
            q.check_markers(text)
    save(args.out / "alternate-kernel.json", alternate_record(q, args, after))
    verify_alternate_bound(q, args, after)
    # Remove only verified raw duplicates; archives retain every unmodified byte.
    for module in MODULES:
        (args.out / "raw" / (module + ".ndjson")).unlink()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("fresh", "alternate", "verify-fresh", "verify-alternate"))
    parser.add_argument("--scope", choices=tuple(SCOPES), required=True)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--head", required=True)
    parser.add_argument("--stage", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path,
                        help="immutable completed stock/closure evidence from the selected driver")
    parser.add_argument("--out", required=True, type=Path,
                        help="separate fresh adapter directory; reuse it for alternate and verification")
    args = parser.parse_args(argv)
    for key in ("repo", "stage", "evidence", "out"):
        setattr(args, key, getattr(args, key).resolve())
    require(len(args.head) == 40 and all(c in "0123456789abcdef" for c in args.head), "full source commit required")
    require(all(os.pathsep not in str(getattr(args, key)) for key in ("repo", "stage", "evidence", "out")),
            "search-path separator in filesystem path")
    require(args.out != args.evidence and args.evidence not in args.out.parents and args.out not in args.evidence.parents
            and args.out != args.stage and args.stage not in args.out.parents and args.out not in args.stage.parents
            and args.repo not in args.out.parents and args.out != args.repo, "separate external adapter output required")
    try:
        if args.phase == "fresh":
            fresh(args)
        elif args.phase == "alternate":
            alternate(args)
        else:
            q, before, _ = route_context(args)
            if args.phase == "verify-fresh":
                verify_fresh_bound(q, args, before)
            else:
                verify_alternate_bound(q, args, before)
            _, after, _ = route_context(args)
            require(before == after, "prerequisite state changed during receipt verification")
        print("PASS_S3_FIXED_SCOPE_" + args.phase.upper().replace("-", "_"))
    except Exception as error:
        if args.out.is_dir():
            failure = args.out / (args.phase + "-failure.json")
            if not failure.exists():
                save(failure, {"schema": "S3_FIXED_SCOPE_KERNEL_FAILURE_V1", "head": args.head,
                               "scope": args.scope, "phase": args.phase,
                               "status": "FAILED_OR_BLOCKED", "error": str(error), **DISPOSITION})
        raise
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)

#!/usr/bin/env python3
"""Replay named literal receiving theorems with the existing Step 4 checkers.

This is orchestration and export inventory checking, not a proof verifier.
Only the pinned Lean kernel checks proofs. No original-unit or supplier
acceptance, alternate-kernel run, or independent dependency rebuild is claimed.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True

SCHEMA = "STEP4_NAMED_EXPORT_REPLAY_SPEC_V1"
STAGE_SCHEMA = "STEP4_NAMED_EXPORT_OWNED_STAGE_V1"
VERIFY = Path("verification/step4-pr333")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
HEX40 = re.compile(r"[0-9a-f]{40}")
PROJECT_PREFIXES = ("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")
LEAN_GITHASH = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def relative_path(value):
    path = PurePosixPath(value)
    require(value and not path.is_absolute() and ".." not in path.parts
            and path.as_posix() == value and "\\" not in value, "invalid relative path: " + value)
    return Path(value)


def module_path(name):
    require(NAME.fullmatch(name) is not None, "invalid Lean module/name: " + name)
    return Path(name.replace(".", "/") + ".lean")


def checked_file(repo, commit, relative, expected=None):
    relative = relative_path(relative)
    path = repo / relative
    require(path.is_file() and path.resolve().is_relative_to(repo), "source escapes repository")
    data = path.read_bytes()
    require(data == git(repo, "show", commit + ":" + relative.as_posix()),
            "live source differs from pinned commit: " + str(relative))
    digest = hashlib.sha256(data).hexdigest()
    require(expected is None or digest == expected, "source digest differs: " + str(relative))
    return data, {"sha256": digest, "bytes": len(data)}


def checkout_identity(repo, commit, clean):
    require(HEX40.fullmatch(commit) is not None, "commit must be a full lowercase SHA-1")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == commit, "checkout HEAD differs")
    status = git(repo, "status", "--porcelain", "--untracked-files=all").decode()
    require(not clean or status == "", "candidate checkout must be clean")
    return {"commit": commit, "tree": git(repo, "rev-parse", commit + "^{tree}").decode().strip(),
            "status": status}


def load_central(repo, commit):
    base = repo / VERIFY
    for relative in ("r2-integration-20261210/qualify.py",
                     "r2-integration-20261210/generate_probes.py",
                     "integration-20261209/analytic/checks.py", "Step4Closure.lean"):
        checked_file(repo, commit, (VERIFY / relative).as_posix())
    for relative in ("r2-integration-20261210", "integration-20261209/analytic", "."):
        sys.path.insert(0, str(base / relative))
    import checks
    import generate_probes
    path = base / "r2-integration-20261210/qualify.py"
    spec = importlib.util.spec_from_file_location("portable_reused_r2_qualify", path)
    r2 = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = r2
    spec.loader.exec_module(r2)
    return checks, generate_probes, r2


def central_bindings(repo, commit):
    files = {VERIFY / "Step4Closure.lean"}
    for module in list(sys.modules.values()):
        file = getattr(module, "__file__", None)
        if file:
            path = Path(file).resolve()
            if path.is_relative_to(repo) and path.suffix == ".py":
                files.add(path.relative_to(repo))
    return {str(p): checked_file(repo, commit, p.as_posix())[1] for p in sorted(files)}


def literal_proposition(text, declaration):
    short = declaration.rsplit(".", 1)[-1]
    matches = re.findall(r"(?ms)^def " + re.escape(short)
                         + r" : Prop :=\n(.*?)(?=\n(?:def |end )|\Z)", text)
    require(len(matches) == 1, "fixture must have one literal `def " + short + " : Prop :=` block")
    return matches[0].strip()


def module_wrapper(source, private_imports):
    """Change only a generated wrapper header; preserve central/literal body bytes."""
    match = re.match(r"\A(?:import [A-Za-z0-9_.]+\n)+", source)
    require(match is not None, "unexpected generated wrapper import header")
    old_header, body = source[:match.end()], source[match.end():]
    imported = re.findall(r"(?m)^import ([A-Za-z0-9_.]+)$", old_header)
    new_header = "module\n\n"
    for module in imported:
        new_header += "public import " + module + "\n"
        if module == "Lean":
            new_header += "meta import Lean\n"
        if module in private_imports:
            new_header += "import all " + module + "\n"
    new_header += "\npublic section\n"
    result = new_header + body
    binding = {
        "generated_legacy_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "module_source_sha256": hashlib.sha256(result.encode()).hexdigest(),
        "checker_and_literal_body_sha256": hashlib.sha256(body.encode()).hexdigest(),
        "old_header": old_header, "new_header": new_header, "body_byte_preserved": True,
        "direct_import_all_only": [m for m in imported if m in private_imports],
        "full_closure_profile_changed": False,
    }
    return result, binding


def checked_cache_inputs(tool, bindings, spec):
    result = {}
    for key, path in (("cache_tool_sha256", tool), ("dependency_bindings_sha256", bindings)):
        require(re.fullmatch(r"[0-9a-f]{64}", spec.get(key, "")) is not None,
                "missing reviewed cache identity: " + key)
        result[key] = sha(path)
        require(result[key] == spec[key], "cache input differs from reviewed specification: " + key)
    return result


def export_inventory(path, required_theorems, allowed_axioms):
    """Inventory only: the unchanged Lean checker validates expression semantics."""
    names, expressions, found, axioms = {0: ""}, set(), {}, []
    metadata = None
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "meta" in row:
                require(metadata is None, "duplicate export metadata")
                metadata = row["meta"]
            if "in" in row:
                item = row.get("str", row.get("num"))
                require(item is not None and item["pre"] in names and row["in"] not in names,
                        "invalid export name table")
                part = item["str"] if "str" in item else str(item["i"])
                names[row["in"]] = ".".join(p for p in (names[item["pre"]], part) if p)
            if "ie" in row:
                require(row["ie"] not in expressions, "duplicate export expression index")
                expressions.add(row["ie"])
            if "axiom" in row:
                name = names[row["axiom"]["name"]]
                require(name in allowed_axioms and name not in axioms, "unapproved/duplicate export axiom")
                axioms.append(name)
            if "thm" in row:
                theorem = row["thm"]
                name = names[theorem["name"]]
                if name in required_theorems:
                    require(name not in found and theorem.get("type") in expressions
                            and theorem.get("value") in expressions,
                            "named theorem missing unique serialized type/proof value: " + name)
                    found[name] = theorem
    require(metadata is not None and metadata["lean"]["version"] == "4.35.0"
            and metadata["lean"]["githash"] == LEAN_GITHASH, "export Lean epoch differs")
    require(set(found) == set(required_theorems), "export omits an actual or literal receiving theorem")
    return {"export_sha256": sha(path), "export_bytes": path.stat().st_size,
            "metadata": metadata, "named_theorems": found, "axioms": sorted(axioms),
            "inventory_only_not_a_proof_verifier": True}


def runtime_binding(runtime, receipt, r2):
    require(sha(runtime / "bin/lean") == r2.COMPILER_SHA256, "pinned compiler hash differs")
    value = json.loads(receipt.read_text())
    selected = ["bin/lean", "bin/leanexport", "bin/leanchecker"]
    observed_sources = [p for p in ("src/lean/LeanChecker.lean", "src/lean/LeanExport.lean",
                                   "src/lean/LeanExport/Basic.lean") if (runtime / p).is_file()]
    if value.get("schema") == "S4Q_PINNED_LEAN_RUNTIME_AUTHENTICATION_V1":
        result = r2.validate_runtime(receipt, {"path": str(runtime / "bin/lean"),
                                             "sha256": r2.COMPILER_SHA256})
        result.update(kind="CANONICAL_R2_RUNTIME_RECEIPT_REVALIDATED", canonical_r2_runtime_receipt=True)
        members = receipt.with_name("runtime-members.jsonl")
    else:
        require(value.get("schema") == "R2_GWIN_AUTHENTICATED_ARCHIVE_MANIFEST_RECHECK_V1"
                and value.get("status") == "PASS" and value.get("errors") == []
                and value.get("source_comparison_status") == "PASS"
                and value.get("source_comparison_not_reclassified") is True
                and value.get("source_archive_sha256") == r2.ARCHIVE_SHA256
                and Path(value["installed_root"]).resolve() == runtime,
                "unsupported or incomplete parent runtime receipt")
        members = receipt.with_name("members.json")
        require(sha(members) == value["members_sha256"], "parent runtime member manifest changed")
        rows = json.loads(members.read_text())
        require(len(rows) == value["checked_members"] == 12770
                and len({row["path"] for row in rows}) == len(rows), "runtime member denominator differs")
        by_name = {row["path"]: row for row in rows}
        for name in selected:
            row = by_name[name]
            path = runtime / relative_path(name)
            require(path.stat().st_size == row["bytes"] and sha(path) == row["sha256"],
                    "live selected runtime member differs: " + name)
        result = {"kind": "REUSED_PARENT_ARCHIVE_MEMBER_RECHECK_WITH_SELECTED_LIVE_BINDINGS",
                  "canonical_r2_runtime_receipt": False, "full_manifest_rehashed_by_this_run": False,
                  "receipt_sha256": sha(receipt), "members_sha256": sha(members), "member_count": len(rows)}
    result["selected_live_members"] = {p: {"sha256": sha(runtime / p),
        "bytes": (runtime / p).stat().st_size} for p in selected + observed_sources}
    result["observed_sources_not_claimed_as_archive_members"] = observed_sources
    return result, members


def replay(args):
    spec_bytes = args.spec.read_bytes()
    spec = json.loads(spec_bytes)
    require(spec.get("schema") == SCHEMA, "unsupported replay specification")
    source, central, runtime = [p.resolve() for p in (args.source, args.central, args.runtime)]
    stage, out = args.stage.absolute(), args.out.absolute()
    require(not stage.is_symlink() and not out.exists(), "stage must not be a symlink; output must be new")
    stage, out = stage.resolve(), out.resolve()
    protected = [source, central, runtime, *[p.resolve() for p in args.dependency_path]]
    require(all(not stage.is_relative_to(p) and not p.is_relative_to(stage)
                and not out.is_relative_to(p) for p in protected), "stage/output overlaps protected input")
    require(not out.is_relative_to(stage) and not stage.is_relative_to(out), "stage and output must be disjoint")
    source_id = checkout_identity(source, spec["source_commit"], True)
    central_id = checkout_identity(central, spec["central_commit"], False)
    checks, probes, r2 = load_central(central, spec["central_commit"])
    fixture = spec["fixture"]
    require(HEX40.fullmatch(fixture["freeze_commit"]) is not None
            and fixture["freeze_commit"] != spec["source_commit"], "fixture needs an earlier full freeze commit")
    subprocess.run(["git", "-C", str(source), "merge-base", "--is-ancestor",
                    fixture["freeze_commit"], spec["source_commit"]], check=True)
    fixture_data, fixture_bound = checked_file(source, spec["source_commit"], fixture["path"], fixture["sha256"])
    require(fixture_data == git(source, "show", fixture["freeze_commit"] + ":" + fixture["path"]),
            "fixture bytes differ from separate freeze")
    modules = {row["module"]: row for row in spec["modules"]}
    roots = spec["roots"]
    require(modules and len(modules) == len(spec["modules"]) and roots, "empty/duplicate modules or roots")
    require(all(probes.NAME.fullmatch(name) is not None for name in modules),
            "candidate/support modules must use the central checker's fully qualified names")
    reserved = ("ReplayExact", "ReplayClosure", "Step4Closure", "ReplayControl", "ReplayReject")
    require(fixture["module"] not in modules and not fixture["module"].startswith(reserved)
            and all(not name.startswith(reserved) for name in modules), "source module collides with replay helpers")
    for key in ("root", "receiver"):
        require(len({row[key] for row in roots}) == len(roots), "duplicate root/receiver")
    require(not ({r["root"] for r in roots} & {r["receiver"] for r in roots}), "receiver aliases actual root")
    for row in roots:
        for key in ("root", "receiver", "expected"):
            require(NAME.fullmatch(row[key]) is not None, "invalid declaration name")
        require(row["module"] in modules, "root has no bound source module")
        absent = subprocess.run(["git", "-C", str(source), "cat-file", "-e",
            fixture["freeze_commit"] + ":" + modules[row["module"]]["path"]],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        require(absent.returncode == 128, "this narrow procedure requires new candidate files after the freeze")
    fixture_imports = probes.source_imports(fixture_data.decode())
    require(not any(m in modules or m.startswith(PROJECT_PREFIXES) for m in fixture_imports),
            "independent fixture imports candidate/project code")
    owner = {"schema": STAGE_SCHEMA, "source_commit": spec["source_commit"],
             "central_commit": spec["central_commit"], "spec_sha256": hashlib.sha256(spec_bytes).hexdigest(),
             "driver_sha256": sha(Path(__file__))}
    marker = stage / "owner.json"
    if stage.exists():
        require(marker.is_file() and json.loads(marker.read_text()) == owner, "stage is not owned by this exact replay")
    else:
        stage.mkdir(parents=True)
        save(marker, owner)
    out.mkdir(parents=True)
    (out / "spec.json").write_bytes(spec_bytes)
    shutil.copyfile(__file__, out / "driver.py")
    objects = stage / "objects"
    deleted = []
    if objects.exists():
        require(not objects.is_symlink() and objects.resolve().parent == stage, "owned object path escaped stage")
        deleted = [{"path": p.relative_to(objects).as_posix(), "sha256": sha(p), "bytes": p.stat().st_size}
                   for p in sorted(objects.rglob("*")) if p.is_file()]
        shutil.rmtree(objects)
    objects.mkdir()
    save(out / "deleted-owned-objects.json", deleted)
    generated = {}
    wrapper_headers = {}

    def write(module, data):
        path = stage / module_path(module)
        require(not path.is_symlink(), "generated source path is a symlink")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data if isinstance(data, bytes) else data.encode())
        generated[path.relative_to(stage).as_posix()] = {"sha256": sha(path), "bytes": path.stat().st_size}

    def write_wrapper(module, text):
        rewritten, binding = module_wrapper(text, set(modules) | {fixture["module"]})
        wrapper_headers[module_path(module).as_posix()] = binding
        write(module, rewritten)

    write(fixture["module"], fixture_data)
    source_bindings = {fixture["path"]: fixture_bound}
    for module, row in modules.items():
        require(module_path(module).as_posix() == row["path"], "candidate path does not match module")
        data, source_bindings[row["path"]] = checked_file(source, spec["source_commit"], row["path"], row["sha256"])
        require(fixture["module"] not in probes.source_imports(data.decode()), "candidate imports expectation fixture")
        write(module, data)
    order = r2.project_order(stage, list(modules))
    require(set(order) == set(modules), "project dependency source missing from pinned specification")
    rows = [{"root": r["root"], "expected": r["expected"], "module": r["module"],
             "fixture_module": fixture["module"]} for r in roots]
    opens = spec.get("open_namespaces", [])
    require(all(NAME.fullmatch(n) for n in opens), "invalid open namespace")
    opening = "\nopen " + " ".join(opens) + "\n" if opens else "\n"
    consumer = probes.consumer(rows, checks) + opening
    receivers = []
    for row in roots:
        literal = literal_proposition(fixture_data.decode(), row["expected"])
        consumer += "\ntheorem " + row["receiver"] + " :\n  " + literal + " :=\n  @" + row["root"] + "\n"
        receivers.append({**row, "literal_proposition": literal, "fixture_sha256": fixture["sha256"]})
    write_wrapper("ReplayExact", consumer)
    controls = probes.control_sources(checks)
    for name, (text, _) in controls.items():
        write_wrapper("ReplayControl" + name, text)
    negatives = spec.get("negative_controls", [])
    require(len({r["name"] for r in negatives}) == len(negatives), "duplicate domain negative control")
    for row in negatives:
        require(NAME.fullmatch(row["name"]) and "." not in row["name"], "invalid negative control name")
        require(row["root"] in {r["root"] for r in roots}, "negative control must challenge a requested root")
        text = "import Lean\n" + "".join("import " + m + "\n" for m in order)
        text += checks.BINDER_HELPER + "\nnoncomputable section\n" + opening
        expected = "ReplayNegative." + row["name"]
        text += "def " + expected + " : Prop :=\n" + row["proposition"] + "\n"
        write_wrapper("ReplayReject" + row["name"], text + checks.exact_probe(row["root"], expected))
    write("Step4Closure", (central / VERIFY / "Step4Closure.lean").read_bytes())
    graph = stage / "closure-current.jsonl"
    if graph.exists():
        require(not graph.is_symlink() and graph.is_file(), "owned graph output has unexpected kind")
        graph.unlink()
    root_pairs = [(r["root"], r["module"]) for r in roots]
    write("ReplayClosure", "import Step4Closure\n" + "".join("import " + m + "\n" for m in order)
          + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\n"
          + "run_cmd Step4Closure.exportClosure #[\n"
          + ",\n".join("  (`" + r + ", `" + m + ")" for r, m in root_pairs)
          + "] " + json.dumps(str(graph)) + "\n")
    for relative in generated:
        target = out / "sources" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(stage / relative, target)
    save(out / "receiving-terms.json", receivers)
    save(out / "wrapper-headers.json", wrapper_headers)
    state = {"status": "RUNNING", "roots": root_pairs, "commands": [],
             "alternate_checker": "NOT_RUN", "independent_dependency_rebuild": "NOT_RUN",
             "independent_repeat": "NOT_RUN", "original_unit_acceptance": False,
             "proof_acceptance": False, "independent_supplier_admitted": False}
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *[p.resolve() for p in args.dependency_path]]))
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"

    def command(name, argv, reject=None, stdout=None):
        log = out / (name + ".log")
        start = time.monotonic()
        print("START " + name, flush=True)
        with log.open("xb") as errors:
            output = stdout.open("xb") if stdout else None
            try:
                proc = subprocess.Popen(list(map(str, argv)), cwd=stage, env=env,
                    stdout=output or errors, stderr=errors if output else subprocess.STDOUT)
                while True:
                    try:
                        proc.wait(timeout=30)
                        break
                    except subprocess.TimeoutExpired:
                        print("RUNNING " + name + " " + str(round(time.monotonic() - start)) + "s", flush=True)
                        if time.monotonic() - start >= args.timeout:
                            proc.kill()
                            proc.wait()
                            break
            finally:
                if output:
                    output.close()
        item = {"name": name, "argv": list(map(str, argv)), "cwd": str(stage), "exit_code": proc.returncode,
                "seconds": time.monotonic() - start, "log_sha256": sha(log), "rejection_marker": reject}
        if stdout:
            item["stdout"] = {"path": stdout.name, "sha256": sha(stdout), "bytes": stdout.stat().st_size}
        state["commands"].append(item)
        save(out / (name + ".command.json"), item)
        text = log.read_text(errors="replace")
        r2.check_command_result(proc.returncode, text, reject)
        print("PASS " + name, flush=True)
        return text

    def compile_module(module, reject=None):
        path = module_path(module)
        target = objects / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        memory_mb = args.closure_memory_mb if module == "ReplayClosure" else 2048
        argv = [runtime / "bin/lean", "-j1", "-M" + str(memory_mb), "--profile"]
        if module == "ReplayClosure":
            argv.append("--tstack=400000")
        argv += ["--root=" + str(stage), "-o", target, "-i", target.with_suffix(".ilean"), path]
        text = command("compile-" + module, argv, reject)
        require(reject is not None or target.is_file(), "successful compilation emitted no object")
        return text

    try:
        auth, runtime_members = runtime_binding(runtime, args.runtime_receipt.resolve(), r2)
        shutil.copyfile(args.runtime_receipt, out / "runtime-receipt.json")
        with runtime_members.open("rb") as src, gzip.open(out / "runtime-members.gz", "wb") as dst:
            shutil.copyfileobj(src, dst)
        dependencies = {"mode": spec["dependency_mode"], "independent_source_rebuild": False}
        if spec["dependency_mode"] == "authenticated_cache":
            require(all((args.dependency_receipt, args.dependency_bindings, args.dependency_root,
                         args.dependency_path)), "actual dependency replay requires cache receipt/bindings/root/paths")
            receipt = json.loads(args.dependency_receipt.read_text())
            require(receipt["status"] == "PINNED_CACHE_EXTRACTED_AND_BYTE_AUTHENTICATED"
                    and Path(receipt["destination"]).resolve() == args.dependency_root.resolve()
                    and receipt["independent_source_rebuild"] is False, "dependency receipt does not match cache")
            require(all(p.resolve().is_relative_to(args.dependency_root.resolve()) for p in args.dependency_path),
                    "dependency search directory is outside authenticated root")
            tool = args.cache_tool.resolve()
            cache_checked = checked_cache_inputs(tool, args.dependency_bindings, spec)
            text = command("dependency-byte-recheck", [sys.executable, tool, "verify", "--bindings",
                args.dependency_bindings.resolve(), "--destination", args.dependency_root.resolve()])
            checked = json.loads(text)
            require(checked["status"] == "CACHE_BINDINGS_REVALIDATED"
                    and checked["objects"] == receipt["object_count"], "dependency byte recheck incomplete")
            dependencies.update(receipt_sha256=sha(args.dependency_receipt),
                bindings_sha256=cache_checked["dependency_bindings_sha256"],
                cache_tool_sha256=cache_checked["cache_tool_sha256"],
                root=str(args.dependency_root.resolve()), object_count=checked["objects"])
            shutil.copyfile(args.dependency_receipt, out / "dependency-receipt.json")
            shutil.copyfile(args.dependency_bindings, out / "dependency-bindings.jsonl.gz")
        else:
            require(spec["dependency_mode"] == "none" and not args.dependency_path
                    and not any((args.dependency_receipt, args.dependency_bindings, args.dependency_root)),
                    "no-dependency mode cannot silently use cached packages")
        helpers = central_bindings(central, spec["central_commit"])
        inputs = {"source": source_id, "central": central_id, "spec_sha256": owner["spec_sha256"],
                  "driver_sha256": owner["driver_sha256"], "fixture": fixture, "source_bindings": source_bindings,
                  "generated_sources": generated, "central_helpers": helpers, "runtime": auth,
                  "dependencies": dependencies, "lean_path": env["LEAN_PATH"], "stage": str(stage),
                  "wrapper_headers": wrapper_headers, "ordinary_compile_memory_mb": 2048,
                  "legacy_closure_compile_memory_mb": args.closure_memory_mb}
        save(out / "inputs.json", inputs)
        version = command("compiler-version", [runtime / "bin/lean", "--version"])
        require("4.35.0" in version and LEAN_GITHASH in version, "compiler epoch differs")
        compile_module(fixture["module"])
        state["independent_fixture_compile"] = "PASS"
        for module in order:
            compile_module(module)
        for name, (_, diagnostic) in controls.items():
            text = compile_module("ReplayControl" + name, diagnostic)
            if diagnostic is None:
                checks.check_stock_log(text, ["R2ProbeControl.actual"])
        for row in negatives:
            compile_module("ReplayReject" + row["name"], checks.TYPE_FAILURE)
        state["axioms"] = checks.check_stock_log(compile_module("ReplayExact"), [r["root"] for r in roots])
        state["stock_exact"] = "PASS"
        compile_module("Step4Closure")
        compile_module("ReplayClosure")
        state["closure"] = r2.audit_graph(graph, root_pairs, list(modules), spec["scope"],
            {"required_actual_inputs": spec["required_actual_inputs"]})
        shutil.copyfile(graph, out / "closure.jsonl")
        save(out / "closure-audit.json", state["closure"])
        export = out / "receiving-terms.export.jsonl"
        command("named-export", [runtime / "bin/leanexport", "ReplayExact", "--",
            *[r["receiver"] for r in roots]], stdout=export)
        state["export_inventory"] = export_inventory(export,
            [r["root"] for r in roots] + [r["receiver"] for r in roots], r2.AXIOMS)
        save(out / "export-inventory.json", state["export_inventory"])
        text = command("fresh-stock-from-export", [runtime / "bin/leanchecker", "--from-export", export])
        require("Lean default kernel accepts the solution" in text, "fresh stock acceptance marker missing")
        state["fresh_stock_kernel"] = "NAMED_LITERAL_EXPORT_EMPTY_STOCK_ENVIRONMENT_PASS"
        state["canonical_full_import_fresh_pass"] = False
        require(source_id == checkout_identity(source, spec["source_commit"], True), "source identity changed")
        require(helpers == central_bindings(central, spec["central_commit"]), "central helper bindings changed")
        require(all(sha(stage / p) == row["sha256"] for p, row in generated.items()), "staged source changed")
        require(all(sha(runtime / p) == row["sha256"] for p, row in auth["selected_live_members"].items()),
                "selected runtime bytes changed during replay")
        state["objects"] = {p.relative_to(objects).as_posix(): {"sha256": sha(p), "bytes": p.stat().st_size}
                            for p in sorted(objects.rglob("*")) if p.is_file()}
        shutil.copytree(objects, out / "objects")
        state["status"] = "STOCK_EXACT_CLOSURE_NAMED_EXPORT_REPLAY_PASS"
    except Exception as error:
        state.update(status="FAILED_OR_BLOCKED", error=str(error))
        raise
    finally:
        if (out / "inputs.json").exists():
            state["inputs_sha256"] = sha(out / "inputs.json")
        save(out / "result.json", state)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("spec", "source", "central", "runtime", "runtime-receipt", "stage", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--dependency-path", type=Path, action="append", default=[])
    for name in ("dependency-receipt", "dependency-bindings", "dependency-root"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--cache-tool", type=Path, default=Path(__file__).with_name("narrow_cache.py"))
    parser.add_argument("--timeout", type=int, default=600, help="per command timeout in seconds")
    parser.add_argument("--closure-memory-mb", type=int, default=2048,
                        help="memory limit for the legacy full-body closure compiler only; no automatic escalation")
    args = parser.parse_args()
    require(args.timeout > 0, "timeout must be positive")
    require(args.closure_memory_mb > 0, "closure memory limit must be positive")
    replay(args)


if __name__ == "__main__":
    main()

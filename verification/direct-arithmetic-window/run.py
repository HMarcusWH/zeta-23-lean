#!/usr/bin/env python3
"""Run the direct-window gates in separate, reproducible source/checker scopes.

The full archive needs a large machine. This runner never treats a resource
refusal, a narrow build, a skipped checker, or an inherited receipt as success.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


stage_api, evidence, routes = load("stage"), load("evidence"), load("routes")
LOCK = json.loads((HERE / "SOURCE_LOCK.json").read_text())


def require(ok, message):
    stage_api.require(ok, message)


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")


def source_policy_command(repo, output):
    return [sys.executable, "-B", "-m", "research.RHRC.integration.opica_composition.cli",
            "check-descendant", "--repo", repo, "--output", output]


class Run:
    def __init__(self, args):
        self.args = args
        self.profile = routes.profile(args.route)
        self.route_identity = routes.identity(self.profile)
        self.out = args.out.resolve()
        self.out.mkdir(parents=True, exist_ok=True)
        require(not (self.out / "qualification.json").exists(), "output already qualified; use a new run directory")
        self.commands = []

    def route_args(self):
        return [] if self.profile["legacy"] else ["--route", self.profile["name"]]

    def command(self, argv, name, cwd=None, env=None, stdout=None):
        log = self.out / (name + ".log")
        require(not log.exists(), "command log already exists: " + str(log))
        start = time.monotonic()
        argv = [str(x) for x in argv]
        print("RUN", json.dumps(argv), flush=True)
        with log.open("wb") as handle:
            if stdout is None:
                proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                for line in iter(proc.stdout.readline, b""):
                    handle.write(line); handle.flush()
                    sys.stdout.buffer.write(line); sys.stdout.buffer.flush()
                rc = proc.wait()
            else:
                require(not stdout.exists(), "fresh export destination already exists")
                with stdout.open("wb") as exported:
                    rc = subprocess.run(argv, cwd=cwd, env=env, stdout=exported, stderr=handle).returncode
        row = {"argv": argv, "cwd": str(cwd) if cwd else None, "exit_code": rc,
               "duration_seconds": time.monotonic() - start, "log": log.name,
               "log_sha256": evidence.digest(log)}
        if stdout is not None:
            row["stdout_path"] = str(stdout)
            row["stdout_sha256"] = evidence.digest(stdout)
            row["stdout_bytes"] = stdout.stat().st_size
        self.commands.append(row)
        write(self.out / "commands.json", self.commands)
        require(rc == 0, "command failed with exit " + str(rc) + ": " + " ".join(argv))
        return row

    def identity(self):
        require(self.args.stage and self.args.source, "--stage and --source required")
        source = stage_api.verify_stage(self.args.stage.resolve(), self.args.source.resolve(), self.profile["name"])
        require(source["development_only"] is False, "acceptance runner requires committed source; development is not qualification")
        shutil.copyfile(self.args.source, self.out / "source.json")
        run_id = os.environ.get("GITHUB_RUN_ID") or os.environ.get("DIRECT_WINDOW_RUN_ID")
        attempt = os.environ.get("GITHUB_RUN_ATTEMPT") or os.environ.get("DIRECT_WINDOW_RUN_ATTEMPT")
        require(run_id and attempt, "set DIRECT_WINDOW_RUN_ID and DIRECT_WINDOW_RUN_ATTEMPT outside Actions")
        write(self.out / "context.json", {"head": source["head"], "tree": source["tree"],
              "run_id": run_id, "run_attempt": attempt, **self.route_identity})
        return source

    def finish(self, phase):
        self.command([sys.executable, "-B", HERE / "stage.py", "--verify-stage", "--stage", self.args.stage,
                      "--receipt", self.args.source, *self.route_args()], "source-after")
        write(self.out / "result.json", {"phase": phase, "status": "passed", **self.route_identity})
        evidence.write(self.out, phase, self.profile["name"])


def source_env(prefix):
    return dict(os.environ, PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"],
                LEAN_ABORT_ON_PANIC="1", LAKE_ARTIFACT_CACHE="false",
                MATHLIB_CACHE_GET_URL="https://cache.mathlib.org/mathlib4")


def source_tools(prefix):
    return {"source-" + name: evidence.digest(prefix / "bin" / name)
            for name in ("lean", "lake", "leanchecker")}


def exporter_identity(exporter):
    commit = subprocess.check_output(["git", "-C", str(exporter.parents[3]), "rev-parse", "HEAD"], text=True).strip()
    require(commit == LOCK["exporter"]["commit"], "exporter source commit mismatch")
    return evidence.digest(exporter)


def verify_challenge_inputs(work, expected):
    require(stage_api.staged_files(work) == expected, "prepared challenge source/configuration bytes changed")


def verify_packages(stage):
    manifest = json.loads((stage / "lake-manifest.json").read_text())
    verified = {}
    for package in manifest["packages"]:
        require(package["type"] == "git", "unlocked package kind")
        path = stage / ".lake/packages" / package["name"]
        head = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"]).decode().strip()
        require(head == package["rev"], "package commit drift: " + package["name"])
        require(not subprocess.check_output(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=all"]).strip(),
                "package source changed: " + package["name"])
        verified[package["name"]] = {"commit": head, "status": "clean"}
    return verified


def prepare_dependencies(run, work, prefix):
    """Initialize pinned dependency metadata before the read-only proof build."""
    manifest = (work / "lake-manifest.json").read_bytes()
    before = verify_packages(work)
    require(before.get("mathlib", {}).get("commit") == LOCK["mathlib"], "preparation Mathlib pin mismatch")
    write(run.out / "dependency-packages-before.json", before)
    env = dict(source_env(prefix), LEAN_NUM_THREADS=str(run.args.jobs))
    run.command([prefix / "bin/lake", "build", "Mathlib"], "prepare-mathlib-metadata", work, env)
    require((work / "lake-manifest.json").read_bytes() == manifest, "dependency preparation changed the manifest")
    after = verify_packages(work)
    require(after == before, "dependency preparation changed package identities")
    write(run.out / "dependency-packages-after.json", after)
    print("DIRECT_WINDOW_DEPENDENCIES_PREPARED", LOCK["mathlib"], flush=True)


def sandbox(stage, prefix, audit=None, writable=False, exporter=None, jobs=2):
    require(shutil.which("bwrap") is not None, "bubblewrap is required")
    stage, prefix = stage.resolve(), prefix.resolve()
    (stage / ".lake/build").mkdir(parents=True, exist_ok=True)
    # Hide home directories, credentials, and the independently judging toolchain.
    # Source, dependencies, and the source compiler are read-only. Build output,
    # an explicit audit directory, and private temporary storage are writable.
    cmd = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL",
           "--ro-bind", "/", "/", "--tmpfs", "/tmp", "--tmpfs", "/home", "--tmpfs", "/root",
           "--tmpfs", "/opt", "--ro-bind", str(prefix), "/opt/direct-window-lean",
           "--ro-bind", str(stage), str(stage), "--proc", "/proc", "--dev", "/dev",
           "--chdir", str(stage), "--clearenv", "--setenv", "PATH", "/opt/direct-window-lean/bin:/usr/bin:/bin",
           "--setenv", "HOME", "/tmp", "--setenv", "LEAN_ABORT_ON_PANIC", "1",
           "--setenv", "LAKE_ARTIFACT_CACHE", "false", "--setenv", "LEAN_NUM_THREADS", str(jobs)]
    if writable:
        path = str(stage / ".lake/build"); cmd += ["--bind", path, path]
    if audit:
        audit.mkdir(parents=True, exist_ok=True)
        cmd += ["--bind", str(audit.resolve()), str(audit.resolve()),
                "--setenv", "DIRECT_WINDOW_AUDIT_DIR", str(audit.resolve())]
    if exporter:
        cmd += ["--ro-bind", str(exporter.resolve()), "/opt/direct-window-exporter"]
    return cmd + ["--"]


def resource_pilot(source, stage, out, full=False):
    info = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, value = line.split(":", 1)
        info[key] = int(value.strip().split()[0]) * 1024
    disk = shutil.disk_usage(stage)
    available = info["MemAvailable"]
    cgroup = None
    for limit_path, used_path in (("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current"),
                                 ("/sys/fs/cgroup/memory/memory.limit_in_bytes", "/sys/fs/cgroup/memory/memory.usage_in_bytes")):
        limit, used = Path(limit_path), Path(used_path)
        if limit.is_file() and used.is_file() and limit.read_text().strip().isdigit():
            maximum, current = int(limit.read_text()), int(used.read_text())
            if maximum < 2**60:
                cgroup = {"maximum_bytes": maximum, "current_bytes": current}
                available = min(available, max(0, maximum - current))
                break
    result = {"source_scope": source["scope"], "owner_counts": source["owner_counts"],
              "source_bytes": source["source_bytes"], "cpu_count": os.cpu_count(),
              "memory_available_bytes": available, "host_memory_available_bytes": info["MemAvailable"],
              "cgroup_memory": cgroup, "disk_available_bytes": disk.free,
              "full_run_requested": full,
              "full_guard_memory_bytes": 192 * 1024**3, "full_guard_disk_bytes": 300 * 1024**3,
              "guard_interpretation": "Conservative operational guard; not a proved minimum or guaranteed sufficient capacity."}
    write(out, result)
    if full:
        require(source["scope"] == "terminal", "full resource pilot needs the complete source closure")
        require(available >= result["full_guard_memory_bytes"] and disk.free >= result["full_guard_disk_bytes"],
                "full original supplier exceeds this runner's resource guard; select a sufficiently provisioned large runner")
    return result


def bootstrap_tools(run, work, source_prefix):
    work.mkdir(parents=True, exist_ok=True)
    exporter = work / "lean4export"
    require(not exporter.exists(), "exporter directory already exists; use a fresh tools directory")
    run.command(["git", "clone", "--no-checkout", LOCK["exporter"]["repository"], exporter], "clone-exporter")
    run.command(["git", "-C", exporter, "checkout", "--detach", LOCK["exporter"]["commit"]], "pin-exporter")
    (exporter / "lean-toolchain").write_text(LOCK["source_toolchain"] + "\n")
    run.command([source_prefix / "bin/lake", "build", "lean4export"], "build-exporter", exporter, source_env(source_prefix))
    binary = exporter / ".lake/build/bin/lean4export"
    require(binary.is_file(), "missing built exporter")
    write(run.out / "exporter.json", {"commit": LOCK["exporter"]["commit"],
          "source_toolchain": LOCK["source_toolchain"], "binary": str(binary), "sha256": evidence.digest(binary)})
    print("DIRECT_WINDOW_EXPORTER", binary)


def prepare_challenge(run, work, prefix, exporter):
    source = run.identity()
    require(source["scope"] == "terminal", "challenge must be bound to the complete candidate source")
    selected = run.profile
    module = selected["challenge_module"]
    context = json.loads((run.out / "context.json").read_text())
    tools = {**source_tools(prefix), "exporter": exporter_identity(exporter)}
    run.command([prefix / "bin/lean", "--version"], "source-compiler")
    require("version 4.33.1" in (run.out / "source-compiler.log").read_text(), "wrong challenge source compiler")
    work.mkdir(parents=True, exist_ok=False)
    (work / "lean-toolchain").write_text(LOCK["source_toolchain"] + "\n")
    (work / "lakefile.toml").write_text(
        f'name = "{module}"\n[[require]]\nname = "mathlib"\n'
        f'git = "https://github.com/leanprover-community/mathlib4"\nrev = "{LOCK["mathlib"]}"\n'
        f'[[lean_lib]]\nname = "{module}"\n')
    manifest = json.loads((HERE / "epoch-lean-4.33.1/lake-manifest.json").read_text())
    manifest["name"] = module
    write(work / "lake-manifest.json", manifest)
    challenge_source = work / (module + ".lean")
    shutil.copyfile(selected["home"] / "comparator" / challenge_source.name, challenge_source)
    input_files = stage_api.staged_files(work)
    run.command([prefix / "bin/lake", "exe", "mathlib/cache", "get"], "challenge-mathlib-cache", work, source_env(prefix))
    verify_challenge_inputs(work, input_files)
    prepare_dependencies(run, work, prefix)
    run.command(sandbox(work, prefix, writable=True, jobs=run.args.jobs) + ["lake", "build", module], "build-challenge")
    target = run.out / "challenge.export"
    config = routes.comparator_config(selected)
    run.command(sandbox(work, prefix, exporter=exporter) +
                stage_api.comparator_export_command("lake", "/opt/direct-window-exporter", module, config),
                "export-challenge", stdout=target)
    require(source_tools(prefix) == {k: tools[k] for k in ("source-lean", "source-lake", "source-leanchecker")} and
            exporter_identity(exporter) == tools["exporter"], "challenge tools changed during preparation")
    verify_challenge_inputs(work, input_files)
    verify_packages(work)
    run.command([sys.executable, "-B", HERE / "stage.py", "--verify-stage", "--stage", run.args.stage,
                 "--receipt", run.args.source, *run.route_args()], "challenge-source-after")
    write(run.out / "challenge.json", {"schema": "DIRECT_WINDOW_CHALLENGE_V1", **context,
          "sha256": evidence.digest(target), "bytes": target.stat().st_size,
          "source_toolchain": LOCK["source_toolchain"], "mathlib": LOCK["mathlib"],
          "source_sha256": evidence.digest(challenge_source),
          "input_files": input_files,
          "candidate_source_sha256": evidence.digest(run.out / "source.json"),
          "source_lock_sha256": evidence.digest(HERE / "SOURCE_LOCK.json"),
          "config_sha256": evidence.digest(selected["config_path"]),
          "exporter_commit": LOCK["exporter"]["commit"], "tool_sha256": tools,
          "commands_sha256": evidence.digest(run.out / "commands.json")})


def proof_phase(run, phase, source):
    prefix = run.args.source_prefix.resolve()
    stage = run.args.stage.resolve()
    verify_packages(stage)
    run.command([prefix / "bin/lean", "--version"], "source-compiler")
    require("version 4.33.1" in (run.out / "source-compiler.log").read_text(), "wrong source compiler")
    if phase in {"supplier-frontier", "common-terminal"}:
        resource_pilot(source, stage, run.out / "resource-pilot.json", full=True)
    audit = run.out / "audit"
    targets = run.profile["proof_targets"][phase]
    cleanup_log = (run.out / "completed-setup-cleanup.log").open("w")
    cleanup = subprocess.Popen([sys.executable, "-B", HERE / "cleanup_completed.py", stage], stdout=cleanup_log, stderr=subprocess.STDOUT)
    try:
        run.command(sandbox(stage, prefix, audit, writable=True, jobs=run.args.jobs) + ["lake", "build", *targets], "build")
    finally:
        cleanup.terminate(); cleanup.wait(timeout=35); cleanup_log.close()
    run.command(sandbox(stage, prefix, audit, jobs=run.args.jobs) +
                ["lake", "env", "lean", run.profile["audit_paths"][phase]], "audit")
    for expected in run.profile["expected_paths"].get(phase, []):
        run.command(sandbox(stage, prefix, jobs=run.args.jobs) + ["lake", "env", "lean", expected], "expected-type")
    verify_packages(stage)


def independent_replay(run, source):
    args = run.args
    require(args.original and args.replay_stage and args.reference_evidence and args.source_prefix,
            "independent replay needs original source, a fresh replay stage, reference evidence, and source compiler")
    common = args.stage.resolve()
    fresh = evidence.fresh_replay_path(common, args.replay_stage)
    context = json.loads((run.out / "context.json").read_text())
    # Fail before the large reconstruction if any common reference is absent,
    # stale, from another attempt, or does not cover the requested roots.
    for phase in evidence.AUDIT_PHASES:
        reference = args.reference_evidence.resolve() / phase
        receipt = evidence.verify(reference, phase, run.profile["name"])
        evidence.same_identity(receipt, context, phase + " reference")
        require(evidence.source_identity(json.loads((reference / "source.json").read_text())) ==
                evidence.source_identity(source), "reference source epoch differs")
        if phase != "native-frontier":
            require(evidence.digest(reference / "source.json") == evidence.digest(args.source),
                    "reference full source differs")
    prefix = args.source_prefix.resolve()
    tools = source_tools(prefix)
    resource_pilot(source, common, run.out / "resource-pilot.json", full=True)
    replay_source = run.out / "replay-source.json"
    run.command([sys.executable, "-B", HERE / "stage.py", "--repo", args.repo.resolve(),
                 "--original", args.original.resolve(), "--stage", fresh, "--receipt", replay_source,
                 "--head", source["head"], "--scope", "terminal", *run.route_args()], "reconstruct-source")
    require(replay_source.read_bytes() == args.source.read_bytes(), "fresh source reconstruction differs from common source")
    # This stage starts with no project cache or dependency directory. Only the
    # official pinned package checkout/cache preparation runs outside isolation.
    require(not (fresh / ".lake").exists(), "source reconstruction unexpectedly inherited a project cache")
    run.command([prefix / "bin/lake", "exe", "mathlib/cache", "get"], "replay-mathlib-cache", fresh, source_env(prefix))
    preparation = run.out / "dependency-preparation"
    run.command([sys.executable, "-B", HERE / "run.py", "prepare-dependencies", "--stage", fresh,
                 "--source", replay_source, "--source-prefix", prefix, "--jobs", args.jobs,
                 "--out", preparation, *run.route_args()], "prepare-replay-dependencies")
    # Lake may compile its newly generated configuration during preparation;
    # no project proof object is allowed before the independently owned build.
    before = evidence.project_artifacts(fresh)
    project_objects = {p: h for p, h in before.items() if p.startswith(".lake/build/")}
    require(not project_objects, "dependency preparation introduced project proof objects")
    write(run.out / "reconstruction.json", {"schema": "DIRECT_WINDOW_RECONSTRUCTION_V1",
          "common_stage": str(common), "replay_stage": str(fresh), "stage_existed_before": False,
          "project_objects_before_build": project_objects, "fresh_configuration_before_build": before,
          "source_sha256": evidence.digest(replay_source), **run.route_identity})
    for phase in evidence.AUDIT_PHASES:
        run.command([sys.executable, "-B", HERE / "run.py", phase, "--stage", fresh,
                     "--source", replay_source, "--source-prefix", prefix, "--jobs", args.jobs,
                     "--out", run.out / "replayed" / phase, *run.route_args()], "replay-" + phase)
    run.command([sys.executable, "-B", HERE / "evidence.py", "compare-replay", run.out,
                 "--reference-evidence", args.reference_evidence.resolve(), "--replayed-evidence", run.out / "replayed",
                 "--source", replay_source, "--context", run.out / "context.json",
                 "--output", run.out / "comparison.json", *run.route_args()], "compare-replay")
    run.command([prefix / "bin/lean", "--version"], "source-compiler")
    require("version 4.33.1" in (run.out / "source-compiler.log").read_text(), "wrong stock replay compiler")
    artifacts = evidence.project_artifacts(fresh)
    write(run.out / "project-artifacts.json", artifacts)
    stock_module = run.profile["stock_module"]
    for name, flags in (("stock-kernel", ["--verbose"]), ("fresh-stock-kernel", ["--fresh", "--verbose"])):
        run.command(sandbox(fresh, prefix, jobs=args.jobs) +
                    ["lake", "env", "leanchecker", *flags, stock_module], name)
    require(evidence.project_artifacts(fresh) == artifacts, "stock replay changed project proof objects")
    require(source_tools(prefix) == tools, "source checker binaries changed during replay")
    verify_packages(fresh)
    run.command([sys.executable, "-B", HERE / "stage.py", "--verify-stage", "--stage", fresh,
                 "--receipt", replay_source, *run.route_args()], "replay-source-after")
    write(run.out / "replay.json", {"schema": "DIRECT_WINDOW_STOCK_REPLAY_V1",
          "source_toolchain": LOCK["source_toolchain"], "module": stock_module,
          "modes": ["stock", "fresh-stock"], "tool_sha256": tools,
          "project_artifacts_sha256": evidence.digest(run.out / "project-artifacts.json"),
          "replay_source_sha256": evidence.digest(replay_source), **run.route_identity})


def authenticate_independent(run, source):
    require(run.args.independent_evidence is not None, "--independent-evidence required")
    donor = run.args.independent_evidence.resolve()
    run.command([sys.executable, "-B", HERE / "evidence.py", "independent-replay", donor, "--verify", *run.route_args()],
                "authenticate-independent-replay")
    receipt = json.loads((donor / "qualification.json").read_text())
    context = json.loads((run.out / "context.json").read_text())
    evidence.same_identity(receipt, context, "alternate checker donor")
    require(run.args.source.read_bytes() == (donor / "replay-source.json").read_bytes(), "alternate source differs from replay")
    reconstruction = json.loads((donor / "reconstruction.json").read_text())
    require(str(run.args.stage.resolve()) == reconstruction["replay_stage"], "alternate stage is not the independent rebuild")
    artifacts = json.loads((donor / "project-artifacts.json").read_text())
    require(evidence.project_artifacts(run.args.stage.resolve()) == artifacts, "replayed project artifacts changed before export")
    replay = json.loads((donor / "replay.json").read_text())
    require(source_tools(run.args.source_prefix.resolve()) == replay["tool_sha256"], "alternate source tools differ from replay")
    write(run.out / "independent-binding.json", {"schema": "DIRECT_WINDOW_INDEPENDENT_BINDING_V1", **context,
          "qualification_sha256": evidence.digest(donor / "qualification.json"),
          "project_artifacts_sha256": evidence.digest(donor / "project-artifacts.json"),
          "source_sha256": evidence.digest(donor / "replay-source.json"),
          "replay_stage": reconstruction["replay_stage"], "tool_sha256": replay["tool_sha256"]})
    return artifacts


def authenticate_challenge(run, tools):
    source = run.args.challenge_export.resolve().parent
    binding = json.loads((source / "challenge.json").read_text())
    context = json.loads((run.out / "context.json").read_text())
    evidence.validate_challenge_binding(binding, context, evidence.digest(run.out / "source.json"), tools, run.profile["name"])
    require(evidence.digest(run.args.challenge_export) == binding["sha256"] and
            run.args.challenge_export.stat().st_size == binding["bytes"], "prepared challenge export changed")
    require(binding["commands_sha256"] == evidence.digest(source / "commands.json"), "challenge preparation commands changed")
    commands = evidence.command_records(source, {"source-compiler", "challenge-mathlib-cache", "prepare-mathlib-metadata",
                                                "build-challenge", "export-challenge", "challenge-source-after"})
    target = run.out / "challenge-evidence"; target.mkdir()
    shutil.copyfile(source / "commands.json", target / "commands.json")
    for command in commands:
        shutil.copyfile(source / command["log"], target / command["log"])
    shutil.copyfile(source / "challenge.json", run.out / "challenge-binding.json")
    return binding


def judge_exports(run, source):
    prefix, judge = run.args.source_prefix.resolve(), run.args.judge_prefix.resolve()
    require(run.args.exporter and run.args.challenge_export, "exporter and separately prepared challenge are required")
    require(source["scope"] == "terminal", "alternate checker requires terminal scope")
    tools_before = {**source_tools(prefix), "exporter": exporter_identity(run.args.exporter.resolve())}
    judge_tools = {"judge-lean": judge / "bin/lean", "judge-lake": judge / "bin/lake",
                   "lean-paranoid": judge / "bin/leanchecker-paranoid", "nanoda": judge / "bin/nanoda_bin"}
    judge_tools_before = {name: evidence.digest(path) for name, path in judge_tools.items()}
    challenge = authenticate_challenge(run, tools_before)
    verify_packages(run.args.stage.resolve())
    # The checker phase owns a new export and an empty judge working directory.
    exported = run.out / "solution.export"
    config = run.profile["config_path"]
    exported_command = run.command(sandbox(run.args.stage, prefix, exporter=run.args.exporter) +
                                   stage_api.comparator_export_command("lake", "/opt/direct-window-exporter", run.profile["solution_module"],
                                                                      routes.comparator_config(run.profile)),
                                   "export-solution", stdout=exported)
    judge_work = run.out / "judge"; judge_work.mkdir()
    env = dict(os.environ, PATH=str(judge / "bin") + os.pathsep + os.environ["PATH"])
    run.command([judge / "bin/lean", "--version"], "judge-version", env=env)
    require("version 4.36.0" in (run.out / "judge-version.log").read_text(), "wrong independent judge")
    run.command([judge / "bin/lake", "comparator", "--config", config,
                 "--challenge-from-export", run.args.challenge_export.resolve(), "--solution-from-export", exported],
                "comparator", judge_work, env)
    require("Your solution is okay!" in (run.out / "comparator.log").read_text(errors="replace"), "comparator did not accept")
    require(evidence.digest(exported) == exported_command["stdout_sha256"] and
            exported.stat().st_size == exported_command["stdout_bytes"], "fresh solution export changed during judging")
    require({name: evidence.digest(path) for name, path in judge_tools.items()} == judge_tools_before,
            "judge kernel binaries changed during checking")
    require({**source_tools(prefix), "exporter": exporter_identity(run.args.exporter.resolve())} == tools_before,
            "source/export tools changed during alternate check")
    require(evidence.digest(run.args.challenge_export) == challenge["sha256"], "challenge changed during independent check")
    check = {"judge_toolchain": LOCK["judge_toolchain"], "exporter_commit": LOCK["exporter"]["commit"],
             "config_sha256": evidence.digest(config), "solution_export_sha256": evidence.digest(exported),
             "solution_export_bytes": exported.stat().st_size,
             "challenge_export_sha256": evidence.digest(run.args.challenge_export),
             "tool_sha256": {**tools_before, **judge_tools_before}, "exit_code": 0,
             **run.route_identity}
    write(run.out / "checker.json", check)
    # The huge export remains on the selected runner, outside the small evidence
    # bundle; moving it never substitutes a historical export for this fresh one.
    archive = run.args.export_directory.resolve()
    archive.mkdir(parents=True, exist_ok=True)
    context = json.loads((run.out / "context.json").read_text())
    route_prefix = "" if run.profile["legacy"] else run.profile["name"] + "-"
    destination = archive / (route_prefix + source["head"] + "-" + context["run_id"] + "-" + context["run_attempt"] + ".solution.export")
    require(not destination.exists(), "export archive already contains this candidate")
    exported.replace(destination)
    write(run.out / "export-location.json", {"path": str(destination), "sha256": check["solution_export_sha256"], **run.route_identity})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=[*evidence.PHASES, "resource-pilot", "bootstrap-tools", "prepare-dependencies", "prepare-challenge"])
    p.add_argument("--stage", type=Path)
    p.add_argument("--source", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--repo", type=Path, default=HERE.parents[1])
    p.add_argument("--work", type=Path)
    p.add_argument("--source-prefix", type=Path)
    p.add_argument("--judge-prefix", type=Path)
    p.add_argument("--exporter", type=Path)
    p.add_argument("--challenge-export", type=Path)
    p.add_argument("--export-directory", type=Path)
    p.add_argument("--independent-evidence", type=Path)
    p.add_argument("--original", type=Path)
    p.add_argument("--replay-stage", type=Path)
    p.add_argument("--reference-evidence", type=Path)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--full", action="store_true")
    p.add_argument("--route", choices=routes.CHOICES, default=routes.DEFAULT)
    a = p.parse_args()
    require(1 <= a.jobs <= 128, "jobs must be 1..128")
    run = Run(a)
    if a.phase == "bootstrap-tools":
        bootstrap_tools(run, a.work.resolve(), a.source_prefix.resolve()); return
    if a.phase == "prepare-challenge":
        require(a.stage and a.source and a.work and a.source_prefix and a.exporter,
                "prepare-challenge requires stage, source, fresh work directory, compiler, and exporter")
        prepare_challenge(run, a.work.resolve(), a.source_prefix.resolve(), a.exporter.resolve()); return
    if a.phase == "prepare-dependencies":
        require(a.stage and a.source and a.source_prefix, "dependency preparation needs stage, source receipt, and compiler")
        stage_api.verify_stage(a.stage.resolve(), a.source.resolve(), a.route)
        prepare_dependencies(run, a.stage.resolve(), a.source_prefix.resolve())
        stage_api.verify_stage(a.stage.resolve(), a.source.resolve(), a.route); return
    if a.phase == "resource-pilot":
        source = stage_api.verify_stage(a.stage.resolve(), a.source.resolve(), a.route)
        resource_pilot(source, a.stage.resolve(), run.out / "resource-pilot.json", a.full); return
    source = run.identity()
    if a.phase == "source-lock":
        run.command([sys.executable, "-B", HERE / "controls.py", *run.route_args()], "source-controls")
        run.command([sys.executable, "-O", "-B", HERE / "controls.py", *run.route_args()], "source-controls-optimized")
        resource_pilot(source, a.stage.resolve(), run.out / "resource-pilot.json")
    elif a.phase in {"supplier-frontier", "native-frontier", "common-terminal"}:
        proof_phase(run, a.phase, source)
    elif a.phase == "checker-preflight":
        run.command([sys.executable, "-B", HERE / "controls.py", "--audit", "--source-prefix", a.source_prefix,
                     "--work", a.work / "audit", "--out", run.out / "audit-controls", *run.route_args()], "audit-controls")
        run.command([sys.executable, "-B", HERE / "controls.py", "--checker", "--source-prefix", a.source_prefix,
                     "--judge-prefix", a.judge_prefix, "--exporter", a.exporter,
                     "--work", a.work / "checker", "--out", run.out / "checker-controls", *run.route_args()], "checker-controls")
        shutil.copyfile(run.out / "checker-controls/preflight.json", run.out / "preflight.json")
    elif a.phase == "independent-replay":
        independent_replay(run, source)
    elif a.phase == "alternate-checker":
        require(a.export_directory is not None and a.source_prefix and a.judge_prefix,
                "alternate checker requires export storage and both pinned toolchains")
        artifacts = authenticate_independent(run, source)
        judge_exports(run, source)
        require(evidence.project_artifacts(a.stage.resolve()) == artifacts,
                "independently rebuilt proof objects changed during export/checking")
        verify_packages(a.stage.resolve())
    elif a.phase == "check-generated":
        run.command([sys.executable, "-B", "research/RHRC/tools/materialize_derived_state.py", "--check"],
                    "canonical-generated-state", a.repo.resolve())
        policy_path = run.out / "candidate-policy.json"
        run.command(source_policy_command(a.repo.resolve(), policy_path),
                    "candidate-source-policy", a.repo.resolve())
        routes.validate_source_policy(json.loads(policy_path.read_text()), source, run.profile)
    run.finish(a.phase)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Bounded fixture-first execution of the pinned Family003 source plan.

Default: dry-run. No canonical qualification/admission receipt is produced.
Only consecutive successful steps can unlock later phases; stop at any failure.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from diagnose_imports import sample

PLAN_SHA = "8c79b0dfaea9221e6d816f394127c197e9d399688c03ea34e70b6f8b9e73c2f1"
HEAD = "26ff6788d9bb4633273d751108b99ea205c688b9"
LEAN_SHA = "bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, record):
    with path.open("x") as f:
        json.dump(record, f, indent=2, sort_keys=True)
        f.write("\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("plan", "source-repo", "lean", "cache", "out"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--cache-bindings", type=Path, action="append", default=[])
    cli.add_argument("--max-steps", type=int, default=1)
    cli.add_argument("--timeout", type=int, default=300)
    cli.add_argument("--memory-mb", type=int, default=4096)
    cli.add_argument("--execute", action="store_true")
    args = cli.parse_args()
    require(sha(args.plan) == PLAN_SHA, "exact execution plan differs")
    plan = json.loads(args.plan.read_bytes())
    require(plan["source_head"] == HEAD and len(plan["steps"]) == 4150, "source/schedule population")
    env_git = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    head = subprocess.check_output(["git", "-C", str(args.source_repo), "rev-parse", "HEAD"], env=env_git).decode().strip()
    require(head == HEAD and sha(args.lean) == LEAN_SHA, "source HEAD or compiler executable differs")
    require(sha(plan["projection_path"]) == plan["projection_sha256"] and
            sha(plan["upstream_receipt_path"]) == plan["upstream_receipt_sha256"], "source receipt link differs")
    require(args.max_steps > 0 and 0 < args.timeout <= 3600 and 0 < args.memory_mb <= 16384, "finite bounds required")
    reference = Path(plan["reference_repo"])
    for path, identity in plan["policy_inputs"].items():
        require(sha(reference / path) == identity["sha256"], "reference policy differs: " + path)
    for step in plan["steps"]:
        require(sha(step["source"]) == step["source_sha256"], "planned source differs: " + step["module"])
    for root in (args.source_repo, reference, args.cache, Path(plan["stage"])):
        require(not args.out.resolve().is_relative_to(root.resolve()), "output must be outside input trees")
    objects = args.out / "objects"
    receipts = sorted(args.out.glob("step-*.command.json")) if args.out.exists() else []
    allowed = {}
    for i, file in enumerate(receipts):
        require(file.name == f"step-{i:06d}.command.json", "missing predecessor receipt")
        r = json.loads(file.read_bytes())
        require(r["status"] == "PASS_NARROW_STEP" and r["plan_sha256"] == PLAN_SHA,
                "predecessor failed or plan changed; a fresh attempt is required")
        require(r["step"] == plan["steps"][i] and sha(args.out / r["log"]) == r["log_sha256"], "predecessor source/log differs")
        allowed.update(r["objects"])
    existing = {p.relative_to(objects).as_posix(): sha(p) for p in objects.rglob("*") if p.is_file()} if objects.exists() else {}
    require(existing == allowed, "unrecorded, missing or changed project objects")
    first = len(receipts)
    require(first < len(plan["steps"]), "all planned steps already have receipts")
    if not args.execute:
        print(json.dumps({"status": "DRY_RUN_NO_COMPILER_EXECUTED", "plan_sha256": PLAN_SHA,
                          "completed_steps": first, "next_step": plan["steps"][first],
                          "requires_complete_authenticated_cache": True, "proof_acceptance": False}, indent=2))
        return
    require(args.cache_bindings, "cache binding evidence required")
    args.out.mkdir(parents=True, exist_ok=True)
    objects.mkdir(exist_ok=True)
    helper = args.source_repo / "verification/step4-pr333/r3-gwin-followup-20261210/tools/narrow_cache.py"
    raw = subprocess.check_output(["git", "-C", str(args.source_repo), "show", HEAD + ":" + helper.relative_to(args.source_repo).as_posix()], env=env_git)
    require(hashlib.sha256(raw).hexdigest() == sha(helper), "cache verifier differs from sealed source")
    binding_hashes = {}
    for i, binding in enumerate(args.cache_bindings):
        binding_hashes[str(binding)] = sha(binding)
        with (args.out / f"cache-verify-{first:06d}-{i:02d}.log").open("xb") as stream:
            result = subprocess.run([sys.executable, "-B", str(helper), "verify", "--bindings", str(binding),
                                     "--destination", str(args.cache)], stdout=stream, stderr=subprocess.STDOUT)
        require(result.returncode == 0, "dependency cache authentication failed")
    version = subprocess.check_output([str(args.lean), "--version"], text=True)
    require("eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, "compiler epoch differs")
    sys.path[:0] = [str(reference / "verification/step4-pr333/integration-20261209/analytic"),
                   str(reference / "verification/step4-pr333")]
    import checks
    deps = [args.cache / ".lake/build/lib/lean", *sorted((args.cache / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    require(all(p.is_dir() for p in deps), "dependency directory missing")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *deps])))
    for step in plan["steps"][first:first + args.max_steps]:
        tag = f"step-{step['index']:06d}"
        output = objects / (step["module"].replace(".", "/") + ".olean")
        require(not output.exists(), "step output already exists")
        output.parent.mkdir(parents=True, exist_ok=True)
        command = [str(args.lean), "-j1", "-M" + str(args.memory_mb), "--profile", *step["lean_options"],
                   "--root=" + step["source_root"], "-o", str(output), step["source"]]
        print("START", tag, step["phase"], step["module"], flush=True)
        start, timed_out, samples = time.monotonic(), False, []
        log = args.out / (tag + ".log")
        with log.open("xb") as stream, (args.out / (tag + ".process.jsonl")).open("x") as metrics:
            process = subprocess.Popen(command, cwd=step["source_root"], env=env, stdout=stream, stderr=subprocess.STDOUT)
            while process.poll() is None:
                elapsed = time.monotonic() - start
                observed = sample(process.pid, elapsed)
                samples.append(observed)
                metrics.write(json.dumps(observed, sort_keys=True) + "\n")
                metrics.flush()
                if elapsed >= args.timeout:
                    timed_out = True
                    process.kill()
                    break
                time.sleep(min(2, args.timeout - elapsed))
            rc = process.wait()
        text, error = log.read_text(errors="replace"), None
        try:
            require(not timed_out and rc == step["expected_exit"], "exit/timeout differs from required result")
            require(sha(step["source"]) == step["source_sha256"] and sha(args.lean) == LEAN_SHA, "source/compiler changed")
            if step["expected_exit"] == 0:
                require(output.is_file(), "fresh object absent after successful process")
            if step["check"] == "six_exact_types_binders_axioms":
                checks.check_stock_log(text, [r["root"] for r in plan["roots"]])
            elif step["check"] == "positive_exact_types_binders_axioms":
                checks.check_stock_log(text, ["AnalyticControl.actual"])
            elif step["check"] in ("type_mismatch", "binder_mismatch"):
                checks.check_negative(rc, text, checks.TYPE_FAILURE if step["check"] == "type_mismatch" else checks.BINDER_FAILURE)
        except Exception as failure:
            error = str(failure)
        produced = {p.relative_to(objects).as_posix(): sha(p) for p in output.parent.glob(output.stem + ".*") if p.is_file()}
        receipt = {"schema": "R3_FAMILY003_NARROW_STEP_V1", "status": "PASS_NARROW_STEP" if error is None else "FAILED_OR_BLOCKED_NARROW_STEP",
                   "plan_sha256": PLAN_SHA, "source_head": HEAD, "step": step, "argv": command, "LEAN_PATH": env["LEAN_PATH"],
                   "compiler": version.strip(), "compiler_sha256": LEAN_SHA, "cache_bindings_sha256": binding_hashes,
                   "log": log.name, "log_sha256": sha(log), "exit_code": rc, "timeout": timed_out,
                   "seconds": time.monotonic() - start, "error": error, "objects": produced,
                   "max_sampled_rss_bytes": max((x.get("rss_bytes", 0) for x in samples), default=0),
                   "proof_acceptance": False, "canonical_admission": False, "canonical_qualification": False,
                   "target_root_checks": 6 if error is None and step["check"] == "six_exact_types_binders_axioms" else 0,
                   "closure": "NOT_RUN", "alternate_kernel": "NOT_RUN", "independent_repeat": "NOT_RUN"}
        save(args.out / (tag + ".command.json"), receipt)
        require(error is None, "bounded step failed; later phases were not started: " + str(error))
        print("PASS", tag, flush=True)


if __name__ == "__main__":
    main()

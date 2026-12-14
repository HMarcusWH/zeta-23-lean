#!/usr/bin/env python3
"""Bounded import diagnostic. It never counts as a Family003 root check."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

UPSTREAM_SHA256 = "3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b"
SOURCE_SHA256 = "e3699b0164e7d25f292cfa429ee3ec9c0ab0cf4444cffc705ca57493ff006b13"
LEAN_SHA256 = "bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38"
MODULE = "Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum"
FIRST = "OAI.NumberTheory.DirichletL.Arithmetic.EisensteinCoordinates"
BINDINGS_SHA256 = "6537305aa9003e21931709fb2462a4987c5619e68e57a14c91673ac1c9157bc6"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, value):
    with path.open("x") as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write("\n")


def sample(pid, elapsed):
    result = {"seconds": elapsed, "pid": pid}
    try:
        stat = (Path("/proc") / str(pid) / "stat").read_text().rsplit(")", 1)[1].split()
        hz = os.sysconf("SC_CLK_TCK")
        result.update(state=stat[0], user_cpu_seconds=int(stat[11]) / hz,
                      system_cpu_seconds=int(stat[12]) / hz, rss_bytes=int(stat[21]) * os.sysconf("SC_PAGE_SIZE"))
        status = (Path("/proc") / str(pid) / "status").read_text()
        for field in ("VmRSS", "VmHWM", "VmSwap", "Threads"):
            match = re.search(r"^" + field + r":\s*(.+)$", status, re.M)
            if match:
                result[field] = match.group(1)
    except (OSError, ValueError, IndexError) as error:
        result["sample_unavailable"] = str(error)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--upstream-root", type=Path, required=True)
    cli.add_argument("--upstream-receipt", type=Path, required=True)
    cli.add_argument("--bindings", type=Path, required=True)
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--lean", type=Path, required=True)
    cli.add_argument("--lean-path", required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--case", choices=("gauss", "header"), default="gauss")
    cli.add_argument("--module-header", action="store_true", help="diagnostic variant only; upstream source has no module header")
    cli.add_argument("--timeout", type=int, default=180)
    cli.add_argument("--memory-mb", type=int, default=1024)
    cli.add_argument("--prepare-only", action="store_true")
    args = cli.parse_args()
    require(not args.out.exists(), "fresh output directory required")
    require(0 < args.timeout <= 300 and 0 < args.memory_mb <= 2048, "bounded diagnostic limits")
    require(sha(args.upstream_receipt) == UPSTREAM_SHA256, "upstream receipt differs")
    record = json.loads(args.upstream_receipt.read_bytes())
    original = args.upstream_root / (FIRST.replace(".", "/") + ".lean")
    require(sha(original) == record["source_sha256"][FIRST] == SOURCE_SHA256, "original first source differs")
    raw = original.read_text()
    lines = raw.splitlines(keepends=True)
    header = []
    for line in lines:
        if line.startswith("import ") or not line.strip():
            header.append(line)
        else:
            break
    require(header[0] == "import " + MODULE + "\n" and not raw.startswith("module"), "upstream import syntax differs")
    require(sha(args.lean) == LEAN_SHA256, "compiler executable differs")
    require(sha(args.bindings) == BINDINGS_SHA256, "cache bindings receipt differs")
    bound = []
    with gzip.open(args.bindings, "rt") as stream:
        for line in stream:
            row = json.loads(line)
            if "/" + MODULE.replace(".", "/") + "." in row["path"]:
                path = args.cache / row["path"]
                require(path.stat().st_size == row["bytes"] and sha(path) == row["sha256"], "GaussSum cache artifact differs")
                bound.append(row)
    require(len(bound) == 13 and any(r["path"].endswith(".olean") for r in bound), "GaussSum artifact inventory differs")
    marker = "R3_FAMILY003_" + args.case.upper() + "_IMPORT_REACHED"
    name = "GaussSumImportProbe" if args.case == "gauss" else "EisensteinImportHeaderProbe"
    imports = header[0] if args.case == "gauss" else "".join(header)
    text = ("module\n" if args.module_header else "") + imports + '\n#check Nat\nrun_cmd Lean.logInfo "' + marker + '"\n'
    args.out.mkdir(parents=True)
    source = args.out / (name + ".lean")
    source.write_text(text)
    obj = source.with_suffix(".olean")
    command = [str(args.lean), "-j1", "-M" + str(args.memory_mb), "--profile", "-DautoImplicit=false",
               "--root=" + str(args.out), "-o", str(obj), str(source)]
    inputs = {"schema": "R3_FAMILY003_IMPORT_DIAGNOSTIC_V1", "case": args.case,
              "syntax": "modular_header_diagnostic_variant" if args.module_header else "legacy_import_matching_original",
              "original_has_module_header": False, "probe_has_module_header": args.module_header,
              "original_source": str(original), "original_source_sha256": SOURCE_SHA256,
              "original_header_import_count": sum(x.startswith("import ") for x in header),
              "probe_source_sha256": sha(source), "upstream_receipt_sha256": UPSTREAM_SHA256,
              "cache_bindings_sha256": BINDINGS_SHA256, "gausssum_artifacts": bound,
              "lean_sha256": LEAN_SHA256, "LEAN_PATH": args.lean_path, "argv": command,
              "timeout_seconds": args.timeout, "target_root_checks": 0, "proof_acceptance": False,
              "canonical_admission": False, "stock_qualification": "NOT_RUN"}
    save(args.out / "inputs.json", inputs)
    if args.prepare_only:
        print("PREPARED_IMPORT_DIAGNOSTIC_ONLY", flush=True)
        return
    env = os.environ.copy()
    env["LEAN_PATH"] = args.lean_path
    start = time.monotonic()
    timed_out = False
    samples = []
    with (args.out / "compile.log").open("xb") as log, (args.out / "process.jsonl").open("x") as metrics:
        process = subprocess.Popen(command, cwd=args.out, env=env, stdout=log, stderr=subprocess.STDOUT)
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
        exit_code = process.wait()
    text = (args.out / "compile.log").read_text(errors="replace")
    passed = exit_code == 0 and marker in text and obj.is_file()
    result = {**inputs, "seconds": time.monotonic() - start, "timeout": timed_out,
              "exit_code": exit_code, "object_created": obj.exists(), "marker_observed": marker in text,
              "status": "IMPORT_DIAGNOSTIC_PASS_NO_ROOT_QUALIFICATION" if passed else "IMPORT_DIAGNOSTIC_FAILED_OR_TIMED_OUT",
              "log_sha256": sha(args.out / "compile.log"), "max_sampled_rss_bytes": max((x.get("rss_bytes", 0) for x in samples), default=0),
              "process_samples": len(samples), "original_source_unchanged": sha(original) == SOURCE_SHA256,
              "compiler_executable_unchanged": sha(args.lean) == LEAN_SHA256,
              "object_sha256": sha(obj) if obj.is_file() else None}
    save(args.out / "receipt.json", result)
    print(json.dumps({k: result[k] for k in ("status", "exit_code", "timeout", "seconds", "max_sampled_rss_bytes")}), flush=True)


if __name__ == "__main__":
    main()

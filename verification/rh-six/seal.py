"""Cross-check one job's receipts and index them only after its own checks pass."""
import hashlib
import json
import os
from pathlib import Path
import sys

env = os.environ
out = Path(sys.argv[1])
route, part, theorem, module = (env[k] for k in ("ROUTE", "PART", "THEOREM", "MODULE"))
axioms = sorted(["propext", "Quot.sound", "Classical.choice"])


def check(test):
    if not test:
        raise ValueError(f"inconsistent receipt for {route} {part}")


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def read(name):
    return json.loads((out / name).read_bytes())


def logs_pass(commands, count):
    check(len(commands) == count and
          all(c["exit_code"] == 0 and sha(out / c["log"]) == c["sha256"] for c in commands))


check(part == "both" if route == "tensor" else part in ("lean", "nanoda"))
path = module.replace(".", "/") + ".lean"
result = {}
if route == "tensor":
    path = "research/S5Transfer/" + path
    record = read("tensor/receipt.json")
    check(record["commit"] == env["SOURCE"] and record["verdict"] == "PASS")
    check(record["accepted_by"] == ["Lean default", "Lean paranoid", "nanoda"])
    check(record["root"]["axioms"][theorem] == axioms)
    check(record["controls_sha256"] == sha(out / "tensor/controls.json"))
    check(record["root"]["source_sha256"] == sha(Path("source") / path))
    compiler = record["tools"]["source"]["version"]
    judge = record["tools"]["judge"]
    olean = record["root"]["olean_sha256"]
    kernel = ("tensor/tensor-comparator.log", judge["version"], judge["sha256"]["nanoda_bin"])
elif part == "lean":
    record = read(route + "-lean.json")
    check(record["head"] == env["SOURCE"] and record["type"] == "RiemannHypothesis")
    check(record["axioms"] == axioms and record["source_sha256"] == sha(Path("source") / path))
    logs_pass(record["commands"], 3)
    compiler, olean, kernel = record["lean"], record["olean_sha256"], None
else:
    record = read("kernel/receipt.json")
    check(record["head"] == env["SOURCE"] and record["statement"] == "RiemannHypothesis")
    check(record["axioms"][theorem] == axioms and record["source_sha256"] == sha(Path("source") / path))
    check(record["nanoda_accepted"] and record["lean_kernel_accepted"])
    logs_pass(read("lean-commands.json"), 1)
    compiler, olean = record["compiler"], record["olean_sha256"]
    kernel = ("kernel/comparator.log", compiler, record["tools"]["nanoda_bin"])

check(record["theorem"] == theorem and record["module"] == module and record["tree"] == env["SOURCE_TREE"])
if part != "nanoda":
    result["lean"] = "PASS"
if kernel:
    compare, version, nanoda = kernel
    check(record["run_id"] == env["GITHUB_RUN_ID"] and record["comparator_log_sha256"] == sha(out / compare))
    check(record["statement"].removeprefix("_root_.") == "RiemannHypothesis")
    result.update(nanoda="PASS", judge=version, nanoda_sha256=nanoda, comparator_sha256=sha(out / compare),
                  mathlib=record["mathlib"], exports=record["exports"])
files = {p.relative_to(out).as_posix(): sha(p) for p in sorted(out.rglob("*")) if p.is_file()}
(out / "SHA256SUMS").write_text("".join(h + "  " + p + "\n" for p, h in files.items()))
result.update(route=route, part=part, source_commit=env["SOURCE"], source_tree=env["SOURCE_TREE"],
              source=path, source_sha256=sha(Path("source") / path), olean_sha256=olean,
              theorem=theorem, module=module, statement="RiemannHypothesis", axioms=axioms,
              compiler=compiler, harness_sha=env["GITHUB_SHA"], run=env["GITHUB_RUN_ID"],
              attempt=env["GITHUB_RUN_ATTEMPT"], evidence_sha256=sha(out / "SHA256SUMS"))
(out / "summary.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print("RH_SIX_RECEIPT " + json.dumps(result, sort_keys=True))

"""Cross-check the receipts and print a portable index only after both kernels pass."""
import hashlib
import json
import os
from pathlib import Path
import sys

env = os.environ
out = Path(sys.argv[1])
route = env["ROUTE"]
theorem = env["THEOREM"]
module = env["MODULE"]
axioms = sorted(["propext", "Quot.sound", "Classical.choice"])


def check(test):
    if not test:
        raise ValueError("inconsistent receipt for " + route)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def read(name):
    return json.loads((out / name).read_bytes())


path = module.replace(".", "/") + ".lean"
if route == "tensor":
    path = "research/S5Transfer/" + path
    record = read("tensor/receipt.json")
    check(record["commit"] == env["SOURCE"] and record["verdict"] == "PASS")
    check(record["accepted_by"] == ["Lean default", "Lean paranoid", "nanoda"])
    check(record["root"]["axioms"][theorem] == axioms)
    check(record["controls_sha256"] == sha(out / "tensor/controls.json"))
    compiler = record["tools"]["source"]["version"]
    judge = record["tools"]["judge"]["version"]
    olean = record["root"]["olean_sha256"]
    compare = "tensor/tensor-comparator.log"
    nanoda = record["tools"]["judge"]["sha256"]["nanoda_bin"]
else:
    record = read("kernel/receipt.json")
    lean = read(route + "-lean.json")
    check(all(lean[k] == record[k] for k in
              ("head", "tree", "theorem", "module", "source_sha256", "olean_sha256")))
    check(lean["head"] == env["SOURCE"] and lean["type"] == "RiemannHypothesis")
    check(lean["axioms"] == record["axioms"][theorem] == axioms)
    check(lean["source_sha256"] == sha(Path("source") / path))
    check(lean["lean"] == record["compiler"])
    check(record["nanoda_accepted"] and record["lean_kernel_accepted"])
    check(all(c["exit_code"] == 0 and sha(out / c["log"]) == c["sha256"]
              for c in lean["commands"]) and len(lean["commands"]) == 3)
    compiler = judge = lean["lean"]
    nanoda = record["tools"]["nanoda_bin"]
    olean = lean["olean_sha256"]
    compare = "kernel/comparator.log"

check(record["theorem"] == theorem and record["module"] == module)
check(record["tree"] == env["SOURCE_TREE"] and record["run_id"] == env["GITHUB_RUN_ID"])
check(record["statement"].removeprefix("_root_.") == "RiemannHypothesis")
check(record["comparator_log_sha256"] == sha(out / compare))
files = {p.relative_to(out).as_posix(): sha(p) for p in sorted(out.rglob("*")) if p.is_file()}
(out / "SHA256SUMS").write_text("".join(h + "  " + p + "\n" for p, h in files.items()))
result = dict(route=route, source_commit=env["SOURCE"], source_tree=env["SOURCE_TREE"],
              source=path, source_sha256=sha(Path("source") / path), olean_sha256=olean,
              theorem=theorem, module=module, statement="RiemannHypothesis", axioms=axioms,
              compiler=compiler, mathlib=record["mathlib"], judge=judge, nanoda_sha256=nanoda,
              harness_sha=env["GITHUB_SHA"], run=env["GITHUB_RUN_ID"], attempt=env["GITHUB_RUN_ATTEMPT"],
              comparator_sha256=files[compare], evidence_sha256=sha(out / "SHA256SUMS"),
              exports=record["exports"], lean="PASS", nanoda="PASS")
(out / "summary.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print("RH_SIX_RECEIPT " + json.dumps(result, sort_keys=True))

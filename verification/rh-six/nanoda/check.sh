#!/usr/bin/env bash
# Replay one prebuilt, staged Lean 4.35.0 endpoint through the two kernels.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1 LAKE_ARTIFACT_CACHE=false
exec python3 -I -B - "$0" "$@" <<'PY'
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if len(sys.argv) != 7:
    raise SystemExit("usage: bash check.sh STAGE REPO OUT MODULE THEOREM")
script, stage, repo, out = (Path(s).resolve() for s in sys.argv[1:5])
module, root = sys.argv[5:]
if sys.version_info < (3, 11):
    raise SystemExit("Python 3.11+ required")
if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9']*(\.[a-zA-Z_][a-zA-Z_0-9']*)*", s)
           for s in (module, root)):
    raise SystemExit("invalid module or theorem")
out.mkdir(parents=True, exist_ok=True)
if any(out.iterdir()):
    raise SystemExit("require a fresh receipt directory")

def capture(path, *args):
    return subprocess.check_output(args, cwd=path, text=True).strip()

head = capture(repo, "git", "rev-parse", "HEAD")
tree = capture(repo, "git", "rev-parse", "HEAD^{tree}")
checks = repo / "verification"
helpers = checks / "step4-pr333"
probe = checks / "opica-native-terminal/checker-preflight.sh"
pins = helpers / "s4q-review-20261209/evidence/core-stock/alternate-preflight/checker-tools.sha256"
subprocess.run(["git", "diff", "--exit-code", "--quiet", "HEAD", "--",
                "verification/step4-pr333", "verification/opica-native-terminal/checker-preflight.sh"],
               cwd=repo, check=True)
sys.path.insert(0, str(helpers))
import qualify_shared_alternate as q
from m36_policy import require, parse_axiom_report

require(repo == q.REPO.resolve(), "wrong checker checkout")
rel = Path(*module.split(".")).with_suffix(".lean")
source = stage / rel
obj = stage / ".lake/build/lib/lean" / rel.with_suffix(".olean")
require(source.read_bytes() == subprocess.check_output(["git", "show", "HEAD:" + str(rel)], cwd=repo),
        "staged terminal source differs from main")
require(re.search(r"(?m)^\s*theorem\s+" + re.escape(root.split(".")[-1]) +
                  r"\s*:\s*(?:_root_\.)?RiemannHypothesis\s*:=", source.read_text()),
        "expected the direct RH declaration in this source")
source_hash, object_hash = map(q.sha256, (source, obj))
require((stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
        "wrong stage toolchain")
compiler = capture(stage, "lean", "--version")
require("version 4.35.0," in compiler and q.COMPILER in compiler, "unexpected compiler")
mathlib = stage / ".lake/packages/mathlib"
require(capture(mathlib, "git", "rev-parse", "HEAD") == q.MATHLIB, "unexpected mathlib")
statement = Path("Mathlib/NumberTheory/LSeries/RiemannZeta.lean")
subprocess.run(["git", "diff", "--quiet", "HEAD", "--", str(statement)], cwd=mathlib, check=True)
require((mathlib / statement).is_file() and not (stage / statement).exists(),
        "missing or shadowed Mathlib RH statement")

# Select the shipped tools directly. Compare their hashes with the repository's
# Linux x86_64 pins. Record the runner-distributed bwrap separately.
toolbin = Path(capture(stage, "lean", "--print-prefix")) / "bin"
os.environ["PATH"] = str(toolbin) + os.pathsep + os.environ["PATH"]
os.environ["COMPARATOR_BWRAP"] = "/usr/bin/bwrap"
pinned = {name: digest for digest, name in (line.split() for line in pins.read_text().splitlines())}
tools = {n: q.sha256(toolbin / n) for n in ("lean", "lake", "leanexport", "leanchecker", "nanoda_bin")}
require(all(pinned[n] == digest for n, digest in tools.items()), "checker tool hash mismatch")
preflight = out / "preflight"
q.run(stage, out, "checker-preflight", ["bash", str(probe), str(preflight)])
require((preflight / "checker-preflight-pass.txt").read_text().strip() == "NATIVE_CHECKER_PREFLIGHT_PASS",
        "checker preflight incomplete")
actual = json.loads((preflight / "checker-environment.json").read_text())["tools"]
require(all(actual[n] == digest for n, digest in tools.items()), "preflight tool identity mismatch")
q.check_markers((preflight / "preflight-clean.log").read_text())

# Only the trusted statement has a placeholder. The separately exported solution
# is a direct reference to the requested theorem, with both axiom sets audited.
alias = "six_terminal_rh"
challenge, solution = "SixChallenge", "SixSolution"
config = out / "comparator.json"
q.save(config, {"challenge_module": challenge, "solution_module": solution, "theorem_names": [alias],
                "permitted_axioms": sorted(q.AXIOMS), "enable_nanoda": True})
declaration = f"theorem {alias} : _root_.RiemannHypothesis := "
with tempfile.TemporaryDirectory(prefix="rh-exports-", dir=stage.parent) as tmp:
    work = Path(tmp)
    expected = q.export_module(stage, out, work, challenge, {"Mathlib.NumberTheory.LSeries.RiemannZeta"},
                               [declaration + "by sorry"], [alias])
    candidate = q.export_module(stage, out, work, solution, {module},
        [declaration + "@" + root, "set_option pp.universes false",
         "#print axioms " + root, "#print axioms " + alias], [alias])
    audit = (out / (solution + "-build.log")).read_text()
    axioms = {name: parse_axiom_report(name, audit) for name in (root, alias)}
    require(all(report == sorted(q.AXIOMS) for report in axioms.values()), "unverified axioms: " + str(axioms))
    log = q.run(stage, out, "comparator", ["lake", "comparator", "--config", str(config),
          "--challenge-from-export=" + str(work / (challenge + ".ndjson")),
          "--solution-from-export=" + str(work / (solution + ".ndjson"))])
    q.check_markers(log.read_text())

require(q.sha256(obj) == object_hash and q.sha256(source) == source_hash, "terminal changed during replay")
require(capture(repo, "git", "rev-parse", "HEAD") == head, "source checkout changed")
receipt = out / "receipt.json"
q.save(receipt, {
    "head": head, "tree": tree, "compiler": compiler, "mathlib": q.MATHLIB,
    "run_id": os.getenv("GITHUB_RUN_ID"), "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"),
    "module": module, "theorem": root, "statement": "RiemannHypothesis", "axioms": axioms,
    "source": str(rel), "source_sha256": source_hash, "olean_sha256": object_hash,
    "mathlib_statement_sha256": q.sha256(mathlib / statement), "tools": actual,
    "driver_sha256": q.sha256(script), "helper_sha256": q.sha256(Path(q.__file__)),
    "preflight_sha256": q.sha256(probe), "wrapper": alias, "config_sha256": q.sha256(config),
    "exports": {challenge: expected, solution: candidate}, "comparator_log_sha256": q.sha256(log),
    "nanoda_accepted": True, "lean_kernel_accepted": True,
})
print(receipt.read_text(), flush=True)
PY

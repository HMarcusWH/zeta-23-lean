"""Replay a stock-checked group of shared proofs with independent kernel exports."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import tempfile

from closure_successor import AXIOMS, sha256
from m36_policy import require
from qualify_shared import COMPILER, FREEZE, GROUPS, MATHLIB, fixture, roots, source, verify_inputs
from replay_successor import tracked_inventory
from s3_execution import REPO, git, run, save, timing


# leanexport needs the same built-in constants as the direct S3 comparator.
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land
Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
MARKERS = (
    "Running nanoda kernel on solution", "nanoda kernel accepts the solution",
    "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
    "Your solution is okay!",
)


def check_markers(log):
    lines = log.splitlines()
    for marker in MARKERS:
        require(lines.count(marker) == 1, "missing or repeated comparator evidence: " + marker)
    for start, accept in ((MARKERS[0], MARKERS[1]), (MARKERS[2], MARKERS[3])):
        require(lines.index(start) < lines.index(accept) < lines.index(MARKERS[-1]),
                "inconsistent comparator markers")


def check_stock(stage, out, group):
    head, files = verify_inputs(stage, group)
    stock = json.loads((out / "stock.json").read_bytes())
    closure = json.loads((out / "closure.json").read_bytes())
    expected_roots = roots(group)
    require(stock["roots"] == [list(r) for r in expected_roots]
            and set(closure["roots"]) == {r for r, _, _ in expected_roots}, "different proof roots")
    for receipt in (stock, closure):
        require((receipt["head"], receipt["freeze"], receipt["group"]) == (head, FREEZE, group),
                "different source or proof group")
    require(stock["tree"] == git("rev-parse", "HEAD^{tree}").decode().strip()
            and stock["mathlib"] == MATHLIB and COMPILER in stock["compiler"], "different build identity")
    require(subprocess.check_output(["lean", "--version"], cwd=stage, text=True).strip() == stock["compiler"],
            "Lean binary differs from stock check")
    require(subprocess.check_output(["git", "-C", stage / ".lake/packages/mathlib", "rev-parse", "HEAD"],
                                    text=True).strip() == MATHLIB, "mathlib commit differs")
    original = json.loads((out.parent / "s3-source.json").read_bytes())
    require(original["head"] == head and tracked_inventory(stage) ==
            {**original["sources"], **stock["fixture_sources"]}, "staged sources changed")
    modules = {m for _, m, _ in expected_roots} | {fixture(tag) for tag in files}
    require(set(stock["object_hashes"]) == modules, "incomplete stock object list")
    for module in modules:
        path = stage / ".lake/build/lib/lean" / source(module).with_suffix(".olean")
        require(sha256(path) == stock["object_hashes"][module], "changed object: " + module)
    for tag, content in files.items():
        require((stage / source(fixture(tag))).read_bytes() == content, "staged fixture differs: " + tag)
    with gzip.open(out / "proof-paths.jsonl.gz", "rb") as graph:
        require(hashlib.file_digest(graph, "sha256").hexdigest() == closure["sha256"], "closure graph changed")
    return stock, files


def export_module(stage, out, work, module, imports, declarations, names):
    wrapper = out / (module + ".lean")
    wrapper.write_text("".join(f"import {m}\n" for m in sorted(imports)) + "\n" + "\n".join(declarations) + "\n")
    obj = work / (module + ".olean")
    run(stage, out, module + "-build", ["lake", "env", "lean", "-j1", "--root=" + str(out),
                                       "-o", str(obj), str(wrapper)])
    target = work / (module + ".ndjson")
    start = time.monotonic()
    with target.open("wb") as stream, (out / (module + "-export.log")).open("wb") as log:
        result = subprocess.run(["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"', "_", str(work),
            module, "--", *names, *PRIMITIVES], cwd=stage, stdout=stream, stderr=log)
    timing(out, module + "-export", start, result.returncode, export_bytes=target.stat().st_size,
           roots=names, primitives=len(PRIMITIVES))
    require(result.returncode == 0 and target.stat().st_size > 0, "kernel export failed: " + module)
    return {"source_sha256": sha256(wrapper), "olean_sha256": sha256(obj),
            "export_sha256": sha256(target), "export_bytes": target.stat().st_size}


def main(group, stage, out):
    receipt = out / "alternate.json"
    receipt.unlink(missing_ok=True)
    stock, files = check_stock(stage, out, group)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=stage, text=True).strip()
    os.environ["PATH"] = str(Path(prefix) / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["COMPARATOR_BWRAP"] = "/usr/bin/bwrap"
    run(stage, out, "checker-preflight", ["bash", str(REPO / "verification/opica-native-terminal/checker-preflight.sh"),
                                         str(out / "checker-preflight")])
    items = roots(group)
    names = [f"shared_check_{i}_{root.split('.')[-1]}" for i, (root, _, _) in enumerate(items)]
    challenge, solution = "SharedProofChallenge", "SharedProofSolution"
    config = out / "comparator.json"
    save(config, {"challenge_module": challenge, "solution_module": solution, "theorem_names": names,
                  "permitted_axioms": sorted(AXIOMS), "enable_nanoda": True})
    imports = {fixture(tag) for tag in files}
    digests = {}
    # Both exports are input to the comparator. Keep them outside the artifact
    # directory and release them even if a build or independent kernel fails.
    with tempfile.TemporaryDirectory(prefix="step4-proof-exports-", dir=stage.parent) as temp:
        work = Path(temp)
        for module in (challenge, solution):
            headers = imports if module == challenge else imports | {m for _, m, _ in items}
            declarations = [f"theorem {alias} : {typ} := " + ("by sorry" if module == challenge else "@" + root)
                            for alias, (root, _, typ) in zip(names, items, strict=True)]
            digests[module] = export_module(stage, out, work, module, headers, declarations, names)
        log = run(stage, out, "independent-comparator", ["lake", "comparator", "--config", str(config),
            "--challenge-from-export=" + str(work / (challenge + ".ndjson")),
            "--solution-from-export=" + str(work / (solution + ".ndjson"))])
        check_markers(log.read_text())
    save(receipt, {"head": stock["head"], "tree": stock["tree"], "freeze": FREEZE, "group": group,
                   "compiler": stock["compiler"], "mathlib": MATHLIB, "run_id": os.getenv("GITHUB_RUN_ID"),
                   "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"), "roots": items, "wrapper_names": names,
                   "exports": digests, "config_sha256": sha256(config), "comparator_log_sha256": sha256(log),
                   "stock_receipt_sha256": sha256(out / "stock.json"), "closure_receipt_sha256": sha256(out / "closure.json"),
                   "nanoda_accepted": True, "lean_kernel_accepted": True, "independent_arithmetic_supplier_admitted": False})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.group, args.stage.resolve(), args.out.resolve())

"""Qualify the three direct S3 declarations at the compact compiler epoch."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import time

from closure_successor import CHANNELS, KINDS, AXIOMS, sha256
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from replay_successor import tracked_inventory, direct_elaboration_args, direct_elaboration_profile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
FREEZE = "2a2fefd7b0aa678ae66842423dddef92f5ccf104"
R23 = "994a89572452c01085e1528adc279c7cc4c514e1"
S3 = "Zeta23Arithmetic.Research.Step4Compression.S3."
CONT = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
COMMON = "Zeta23Arithmetic.Research.Step4Compression.Common."
FIXTURE = "S3DirectCompletionExpected"
FMOD = "Step4PR333Expected." + FIXTURE
FNS = "Step4PR333Expected.S3DirectCompletion."
ENOUGH = S3 + "enough_forms_via_projected_coverage_direct"
FAMILY = S3 + "exists_family_covolumeSq_le_via_projected_coverage_direct"
TERMINAL = S3 + "riemannHypothesis_s3_projected_coverage_direct"
ROOTS = [
    (ENOUGH, S3 + "IndependentSupplier", "Enough"),
    (FAMILY, S3 + "IndependentSupplier", "Family"),
    (TERMINAL, S3 + "Terminal", "Terminal"),
]
FORBIDDEN = {
    "Data.enough_forms", "Data.finrank_rows_ne_zero", "Data.ramifiedColumns_fill_rows",
    "Filling.Fits.exists_translate_finrank_comap_le", "exists_few_translates",
    "Data.exists_family_covolumeSq_le", "Data.integral_forms_long", "star_inequality",
    "eventually_primeError_le_rpow",
}
REQUIRED = {
    ENOUGH: {CONT + "m47_direct_enough_supplier_candidate", "Data.m47_actual_positive_row_candidate"},
    FAMILY: {ENOUGH, CONT + "m48_exact_short_of_enough_normalization", "Data.short_forms"},
    TERMINAL: {ENOUGH, FAMILY, COMMON + "rh_of_star_supply", COMMON + "star_of_exact_covolume",
               "Data.short_forms", "Data.s3_integral_forms_long_of_row_pos", "Data.abs_mainHeight_add_remainder_le",
               COMMON + "retained_selector"},
}
DIRS = ("Zeta23/Step4Compression", "Zeta23Arithmetic/Research/Step4Compression")
# The compact stage already contains the R7 native sources, their 4.35
# corrections and the reviewed strict Perron overlay. Its Lake globs are narrower.
ARCHIVED_ANALYTIC_ROOTS = {
    "Zeta23.ThmE.LocalCountChi", "Zeta23.ThmE.LandauChi", "Zeta23.RvM.LocalCount",
    "Zeta23.RHReference.Perron.LiteralRampMellin", "Zeta23.RHReference.Perron.LiteralPerronRectangle",
    "Zeta23.RHReference.Perron.LiteralPerronShift", "Zeta23.ThmE.FullLineChiProof",
    "Zeta23.WeilEF.GoodHeights",
}


def git(*args):
    return subprocess.check_output(["git", "-C", REPO, *args])


def identity():
    return {"head": git("rev-parse", "HEAD").decode().strip(),
            "tree": git("rev-parse", "HEAD^{tree}").decode().strip(), "fixture_freeze": FREEZE,
            "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def read_blob(stream, oid):
    header = stream.readline(128)
    match = re.fullmatch(rb"([0-9a-f]{40}) blob (0|[1-9][0-9]*)\n", header)
    require(match and match[1] == oid, "missing or mismatched staged blob header")
    size = int(match[2])
    data = stream.read(size)
    require(len(data) == size and stream.read(1) == b"\n", "truncated staged blob")
    actual = hashlib.sha1(b"blob " + match[2] + b"\0" + data).hexdigest().encode()
    require(actual == oid, "staged blob content differs from tree")
    return data


def prepare(stage, out):
    git("merge-base", "--is-ancestor", R23, FREEZE)
    git("merge-base", "--is-ancestor", FREEZE, "HEAD")
    fixture = f"verification/step4-pr333/expected/{FIXTURE}.lean"
    target = "Zeta23Arithmetic/Research/Step4Compression/S3/DirectFamilyTarget.lean"
    for path in (fixture, target):
        require(git("show", f"HEAD:{path}") == git("show", f"{FREEZE}:{path}"), f"changed freeze: {path}")
    for _, module, _ in ROOTS:
        path = module.replace(".", "/") + ".lean"
        require(not git("ls-tree", FREEZE, "--", path), f"candidate preceded independent fixture: {path}")
    rows = git("ls-tree", "-r", "-z", "HEAD", "--", *DIRS).split(b"\0")
    with subprocess.Popen(["git", "-C", REPO, "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as batch:
        for row in rows:
            if not row:
                continue
            header, raw = row.split(b"\t", 1)
            path = raw.decode()
            if not path.endswith(".lean"):
                continue
            mode, kind, blob = header.split()
            require((mode, kind) == (b"100644", b"blob"), f"unexpected mode: {path}")
            require(path.startswith(tuple(d + "/" for d in DIRS)) and ".." not in Path(path).parts,
                    "invalid staged path")
            batch.stdin.write(blob + b"\n")
            batch.stdin.flush()
            dest = stage / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(read_blob(batch.stdout, blob))
        batch.stdin.close()
        require(not batch.stdout.read(1) and batch.wait() == 0, "git cat-file batch failed")
    expected = stage / (FMOD.replace(".", "/") + ".lean")
    expected.parent.mkdir(parents=True, exist_ok=True)
    expected.write_bytes(git("show", f"{FREEZE}:{fixture}"))
    require(not any((stage / ".lake/build").rglob("*.olean")), "stale build objects at preparation")
    direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    save(out / "s3-source.json", {**identity(), "sources": tracked_inventory(stage)})


def diagnostic(text):
    """Retain the first actionable compiler diagnostic even after a verbose Lake failure."""
    if len(text) <= 12000:
        return text
    match = re.search(r"(?im)^.*?(?:error(?:\[.*?\])?:|failed to synthesize|uncaught exception)", text)
    if not match or match.start() >= len(text) - 8000:
        return text[-12000:]
    return text[max(0, match.start() - 480):match.start() + 7200] + "\n… log tail …\n" + text[-4000:]


def timing(out, name, start, rc, **fields):
    elapsed = round(time.monotonic() - start, 3)
    with (out / "phase-timings.jsonl.log").open("a") as stream:
        print(json.dumps({"phase": name, "seconds": elapsed, "exit": rc, **fields}, sort_keys=True), file=stream)
    print("TIMING", name, elapsed, "s", flush=True)


def run(stage, out, name, command):
    log = out / (name + ".log")
    start = time.monotonic()
    print("START", name, flush=True)
    with log.open("wb") as stream:
        markers = {}
        if command[:2] == ["lake", "comparator"]:
            with subprocess.Popen(command, cwd=stage, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
                for line in child.stdout:
                    stream.write(line)
                    if line.startswith((b"Running ", b"nanoda kernel accepts", b"Lean default kernel accepts")):
                        markers[line.decode(errors="replace").strip()] = round(time.monotonic() - start, 3)
                rc = child.wait()
        else:
            rc = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT).returncode
    graph = out / "proof-paths.jsonl"
    extra = {"export_bytes": graph.stat().st_size} if name == "export-proof-paths" and graph.exists() else {}
    timing(out, name, start, rc, log_bytes=log.stat().st_size, comparator_marker_seconds=markers, **extra)
    if rc:
        raise RuntimeError(f"{name} exit {rc}\n" + diagnostic(log.read_text(errors="replace")))
    print("PASS", name, flush=True)
    return log


def build_module(stage, out, target, *, preflight=()):
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    # Match the successful R23 compact replay's per-module elaboration. The
    # compact Lake file has narrower globs for Zeta23 than the source tree.
    built = set()

    def build(module, archived_parent=False):
        if module in built:
            return
        path = module.replace(".", "/") + ".lean"
        archived = module in ARCHIVED_ANALYTIC_ROOTS or (archived_parent and module.startswith("Zeta23."))
        if archived or any(path.startswith(d + "/") for d in DIRS):
            source = (stage / path).read_text()
            for line in re.findall(r"^(?:(?:public|private) )?import\s+([^\n]+)", source, re.M):
                for dep in line.split("--", 1)[0].split():
                    if dep.startswith(("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")):
                        build(dep, archived)
            obj = stage / ".lake/build/lib/lean" / Path(path).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            run(stage, out, "module-" + module, ["lake", "env", "lean",
                *direct_elaboration_args(path, profile), "-o", str(obj), path])
        else:
            run(stage, out, "retained-" + module, ["lake", "build", module])
        built.add(module)

    # The pinned shared verifier generates its private fixture imports between
    # the clean-stage check and this call. No other driver can opt into this lane.
    if target == CONT + "QualificationImports" and os.getenv("STEP4_RETAINED_DIR"):
        from retained_stage import restore
        restore(stage, out, "shared", out.name)
    for leaf in preflight:
        from compact_preflight import check_leaf
        build(leaf)
        check_leaf(stage, out, leaf)
    build(target)


def compile_and_compare(stage, out):
    from compact_preflight import ROW
    build_module(stage, out, S3 + "Terminal", preflight=[ROW])
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    path = FMOD.replace(".", "/") + ".lean"
    obj = stage / ".lake/build/lib/lean" / Path(path).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    run(stage, out, "fixture-build", ["lake", "env", "lean", *direct_elaboration_args(path, profile),
                                      "-o", str(obj), path])
    imports = f"import Lean\nimport {FMOD}\nimport {S3}Terminal\n"
    check = out / "S3Stock.lean"
    checks = []
    for name, _, expected in ROOTS:
        typ = FNS + expected
        checks.append(f"example : {typ} := @{name}\n" + challenge(name, typ) + f"\n#print axioms {name}\n")
    check.write_text(imports + "\n".join(checks))
    log = run(stage, out, "rigid-and-axioms", ["lake", "env", "lean", str(check)]).read_text()
    require(log.count(MARKER) == len(ROOTS), "rigid comparison denominator")
    axioms = {root: parse_axiom_report(root, log) for root, _, _ in ROOTS}
    require(all(x is not None for x in axioms.values()), "missing root or nonstandard axioms")
    save(out / "s3-stock.json", {**identity(), "roots": ROOTS, "axioms": axioms,
         "object_sha256": {m: sha256(stage / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean"))
                           for m in {FMOD, *(r[1] for r in ROOTS)}}})
    names = ["s3_direct_check_" + t.lower() for _, _, t in ROOTS]
    for mod in ("S3Challenge", "S3Solution"):
        lines = [f"import {FMOD}"]
        if mod == "S3Solution":
            lines.append(f"import {S3}Terminal")
        for alias, (root, _, t) in zip(names, ROOTS, strict=True):
            value = "by sorry" if mod == "S3Challenge" else "@" + root
            lines.append(f"theorem {alias} : {FNS}{t} := {value}")
        (out / (mod + ".lean")).write_text("\n".join(lines) + "\n")
    save(out / "s3-comparator.json", {"challenge_module": "S3Challenge", "solution_module": "S3Solution",
         "theorem_names": names, "permitted_axioms": sorted(AXIOMS), "enable_nanoda": True})


def audit_graph(path):
    nodes = {}
    root_map = [[r, m] for r, m, _ in ROOTS]
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "schema" in row:
                require(row == {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(nodes),
                                "roots": root_map} and not stream.read(1), "incomplete closure")
                break
            name = row["name"]
            kind = row["kind"]
            require(name not in nodes and kind in KINDS, f"bad record {name}")
            require(kind != "AXIOM" or name in AXIOMS, f"unexpected axiom {name}")
            edges = [set(row[c]) for c in CHANNELS]
            refs = set.union(*edges[:3])
            require(edges[-1] <= refs, f"unknown instance target in {name}")
            nodes[name] = (row["module"], kind, refs)
        else:
            raise ValueError("missing closure footer")
    counts = {}
    union = set()
    for root, module, _ in ROOTS:
        require(nodes[root][:2] == (module, "THEOREM"), f"wrong theorem {root}")
        seen, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            require(name in nodes and name not in FORBIDDEN, f"{root} reaches {name}")
            origin, _, edges = nodes[name]
            require(not origin.startswith("Zeta23.RHReference."), f"{root} uses archived endpoint {name}")
            seen.add(name)
            todo.extend(edges - seen)
        missing = REQUIRED[root] - seen
        require(not missing, f"{root} missing retained/proposed inputs: {sorted(missing)}")
        counts[root] = len(seen)
        union.update(seen)
    require(len(union) == len(nodes), "unreachable closure rows")
    return {"declarations": len(nodes), "counts": counts, "excluded": sorted(FORBIDDEN),
            "required": {r: sorted(v) for r, v in REQUIRED.items()}, "sha256": sha256(path)}


def closure(stage, out):
    objects = out / "objects"
    objects.mkdir(exist_ok=True)
    # Use the same compiled, endpoint-sized closure traversal exercised by
    # the December native receipts. A renamed closed RH proof is ineligible.
    run(stage, out, "auditcore-build", ["lake", "build", "Zeta23.OPICANativeTerminal.AuditCore"])
    guard = out / "S3EndpointCut.lean"
    guard.write_text(f"""import {S3}Terminal
import Zeta23.OPICANativeTerminal.AuditCore
open Lean Elab Command
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let target := `{TERMINAL}
  let stock := mkConst `RiemannHypothesis
  let env := (← getEnv).setExporting false
  let deps ← liftTermElabM (OPICANativeTerminalAudit.closure target)
  for n in deps do
    if n != target then
      let some c := env.find? n | throwError "missing declaration {{n}}"
      let isRH ← liftTermElabM (Meta.withNewMCtxDepth (Meta.isDefEq c.type stock))
      if isRH then throwError "pre-existing unconditional RH used via {{n}}"
  logInfo m!"S3_RH_ENDPOINT_CUT_PASS {{deps.size}}"
""")
    log = run(stage, out, "s3-preexisting-endpoint-cut", ["lake", "env", "lean", "--tstack=400000", str(guard)])
    require(log.read_text().count("S3_RH_ENDPOINT_CUT_PASS") == 1, "endpoint dependency cut incomplete")
    exporter = HERE / "Step4Closure.lean"
    run(stage, out, "exporter-build", ["lake", "env", "lean", f"--root={HERE}",
        "-o", str(objects / "Step4Closure.olean"), str(exporter)])
    driver, graph = out / "S3Closure.lean", out / "s3-closure.jsonl"
    pairs = ",\n".join(f"    (`{r}, `{m})" for r, m, _ in ROOTS)
    driver.write_text(f"import Step4Closure\nimport {S3}Terminal\nset_option maxHeartbeats 0 in\n"
        f"set_option maxRecDepth 8192 in\nrun_cmd do\n  Step4Closure.exportClosure #[\n{pairs}\n  ] "
        + json.dumps(str(graph)) + "\n")
    run(stage, out, "four-channel-export", ["lake", "env", "bash", "-c",
        'export LEAN_PATH="$1:$LEAN_PATH"; exec lean --tstack=400000 "$2"', "_", str(objects), str(driver)])
    save(out / "s3-closure.json", {**identity(), **audit_graph(graph)})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "stock", "closure"))
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    stage, out = args.stage.resolve(), args.out.resolve()
    if args.mode == "prepare":
        prepare(stage, out)
    else:
        lock = json.loads((out / "s3-source.json").read_bytes())
        require(lock == {**identity(), "sources": tracked_inventory(stage)}, "source identity changed")
        (compile_and_compare if args.mode == "stock" else closure)(stage, out)

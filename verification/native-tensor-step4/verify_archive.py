"""Reconcile the two pinned native Step 4 artifacts with this source port, offline."""
from collections import Counter
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1] / "research/NativeTensorStep4"
ARCHIVE = HERE / "archive"
PREFIX = "Zeta23.NativeTensor."
ROOTS = {"s5": "orderOne", "c1": "nativeC1", "finish": "throughGeneratedPair"}
TARGETS = [PREFIX + name for name in (
    "jointHorizon", "orderOne", "absolute", "contraction", "cofinalBoth", "nativeC1",
    "throughGeneratedPair")]
KERNELS = ["Lean default", "Lean paranoid", "nanoda"]
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
S5 = dict(run=52045763127, job=160924847238, artifact=17952795013, file="s5-clean.zip",
          commit="f4b50feade4d6d2415eb3f64bdb1b5c0aaeac3f6",
          tree="7d1aa021fc5a7b4222ce03c137c4feaaae32c4d2",
          sha256="2b2c5f1c91de29c9af0665318b79e825413f15042c020d7fc56ac2d0abb8c4ee")
ORDERED = dict(run=52055154725, job=160955133397, artifact=17955262728, file="ordered-verification.zip",
               commit="2a25171452c064798e05125f9ade28bcef574baf",
               tree="afde51c5c24eef8517cf998dc4382612a2482712",
               sha256="c01e89bfb8667eb37f03d7e30f605a9d41e141af1ffb400ad08ad7ebb50ac555")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def read(z, name):
    return json.loads(z.read(name))


def archive(pin):
    path = ARCHIVE / str(pin["run"]) / pin["file"]
    require(digest(path.read_bytes()) == pin["sha256"], "archive differs: " + pin["file"])
    return ZipFile(path)


def check_modules(z, pin, sources, graph, reports):
    require(read(z, "build/imports.json") == graph, "import graph differs")
    data = z.read("build/modules.jsonl")
    rows = [json.loads(line) for line in data.splitlines()]
    objects, axioms = {}, {}
    for row in rows:
        m = row["module"]
        require(m not in objects and m in graph and set(graph[m]) <= objects.keys(), "order: " + m)
        require(row["exit"] == 0 and row["source"] == digest(sources[m]) and
                row["log"] == digest(z.read("build/logs/" + m + ".log")), "build: " + m)
        if row["cached"]:
            require(pin == ORDERED and m not in reports, "unexpected reuse: " + m)
        else:
            require((row["commit"], row["run"]) == (pin["commit"], str(pin["run"])), "origin: " + m)
        expected = {PREFIX + name: AXIOMS for name in reports.get(m, [])}
        require(row.get("axioms", {}) == expected, "axioms: " + m)
        axioms.update(expected)
        objects[m] = row["objects"]
        require(m.split(".")[-1] + ".olean" in objects[m], "object: " + m)
    require(objects.keys() == graph.keys(), "incomplete build")
    return data, rows, objects, axioms


def check_dependencies(stage, names, origins):
    required = {PREFIX + "prepare", PREFIX + "incompatible", PREFIX + ROOTS[stage],
                "Zeta23.OPICATerminal.exists_right_zero_of_lt_displacement",
                "OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound",
                "OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound"}
    require(required <= names, "missing tensor or native dependency")
    require(("NativeTensor.S5" in origins) == (stage == "s5") and
            ("NativeTensor.C1" in origins) == (stage != "s5"), "supplier crossover")
    receiver = "Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair"
    require(("RiemannHypothesis" in names) == (stage == "finish") and
            (receiver in names) == (stage == "finish"), "terminal order")
    require("sorryAx" not in names and not any(n.endswith((
        ".primeTarget", ".tensor_rh", ".displacement_zero_iff_stock_rh",
        ".displacement_eq_zero", ".tensor_critical_line", ".CriticalLine.riemannHypothesis"
    )) for n in names), "unexpected proof dependency")


def trace(z, stage, report, allowed):
    file = "build/" + stage + "-audit.json"
    audit = read(z, file)
    root = PREFIX + ROOTS[stage]
    require(report["audit"] == digest(z.read(file)) and audit["root"] == root, "audit: " + stage)
    for check in audit["commands"]:
        src = check["command"][-1]
        path = (PORT.parents[1] / "Zeta23/OPICANativeTerminal/AuditCore.lean"
                if src == "NativeAuditCore.lean" else PORT / "audit" / src)
        require(check["exit"] == 0 and check["source"] == digest(path.read_bytes()) and
                check["log"] == digest(z.read("build/audit/" + Path(src).stem + ".log")), src)
    raw = z.read("build/audit/" + root + ".jsonl")
    require(digest(raw) == audit["declarations"], "trace: " + root)
    decls = {}
    for line in raw.splitlines():
        origin, name = json.loads(line)
        require(name not in decls, "duplicate declaration")
        decls[name] = origin
    origins = {m for m in decls.values() if m.startswith(("OAI.", "Zeta23.", "NativeTensor."))}
    require(origins <= allowed and sorted(origins) == audit["project_origins"] and
            len(decls) == audit["count"], "closure: " + root)
    check_dependencies(stage, decls.keys(), origins)
    return dict(root=root, declarations=len(decls), project_modules=len(origins),
                imports=len(allowed), trace_sha256=audit["declarations"]), {
        name for name, origin in decls.items() if origin.startswith("OAI.")}


def check_kernels(receipt, controls, log, axioms):
    require(receipt["targets"] == TARGETS and receipt["verdict"] == "PASS" and
            receipt["accepted_by"] == KERNELS and receipt["axioms"] == axioms and
            receipt["comparator_log_sha256"] == digest(log), "kernel summary")
    require(controls["accepted"] == "clean" and controls["kernels"] == KERNELS and
            controls["rejected"] == ["wrong-statement", "extra-axiom", "tampered"], "controls")
    for kernel in KERNELS:
        require((kernel + " kernel accepts the solution").encode() in log, "missing " + kernel)
    for part in ("challenge", "solution"):
        require(TARGETS == [n for n in receipt["exports"][part]["roots"] if n.startswith(PREFIX)],
                part + " targets")
    require(receipt["statements"]["orderOne"] == ": S5Abs 1 ∧ S5Contract 1 0" and
            receipt["statements"]["nativeC1"] == ": CofinalMomentSliceVanishingErrorBounds" and
            receipt["statements"]["throughGeneratedPair"] == ": _root_.RiemannHypothesis",
            "root statements")


def plan():
    spec = importlib.util.spec_from_file_location("native_build", PORT / "build.py")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    return build, build.plan(build.driver(), "finish")


def check_ordered(z, build, inputs, pin, *, attempt, expected_reuse, first=None):
    """Use one set of module, stage, declaration and kernel checks for both profiles."""
    lock, sources, graph, _, stages = inputs
    data, rows, objects, axioms = check_modules(z, pin, sources, graph, build.REPORTS)
    if first is not None:
        require(first.items() <= objects.items(), "S5 objects differ")
    r = read(z, "checks/receipt.json")
    require(r["commit"] == pin["commit"] and r["tree"] == pin["tree"] and
            r["run_id"] == str(pin["run"]) and r["attempt"] == str(attempt) and
            r["reused"] == sum(row["cached"] for row in rows) == expected_reuse and
            r["controls_sha256"] == digest(z.read("checks/controls.json")) and
            r["exports"] == read(z, "checks/exports.json"), "ordered build identity")
    check_kernels(r, read(z, "checks/controls.json"), z.read("checks/native-comparator.log"), axioms)
    audits, arithmetic, total = [], None, 0
    for stage, members in stages.items():
        report = read(z, "build/" + stage + "-compiled.json")
        part = rows[total:total + len(members)]
        total += len(members)
        prefix = data[:report["bytes"]]
        require({row["module"] for row in part} == members and report == r["stages"][stage] and
                report["commit"] == r["commit"] and report["tree"] == r["tree"] and
                report["source_lock"] == lock["digest"] and report["stage"] == stage and
                report["modules"] == len(members) and report["total"] == total and
                prefix.count(b"\n") == total and report["records"] == digest(prefix), "stage: " + stage)
        allowed = build.closure(graph, "NativeTensor." + build.STAGES[stage])
        audit, shared = trace(z, stage, report, allowed)
        require(arithmetic is None or arithmetic == shared, "arithmetic differs")
        arithmetic = shared
        audits.append(audit)
    require(total == len(rows) and report["bytes"] == len(data), "incomplete ordered records")
    return r, rows, objects, audits, arithmetic



def live(z, commit, tree, run, attempt):
    """Validate a clean job on the event revision. No historical cache exception applies."""
    build, inputs = plan()
    r, rows, objects, audits, shared = check_ordered(
        z, build, inputs, dict(commit=commit, tree=tree, run=run), attempt=attempt, expected_reuse=0)
    require(all(report["cache_enabled"] is False and report["compiler"] == r["tools"]["source"]["version"]
                for report in r["stages"].values()), "expected one clean compiler")
    require(r["mathlib"] == "d13f23b723b8a846827a245b89c10fc7d3f11612" and
            r["tools"] == read(z, "checks/controls.json")["tools"], "native toolchain differs")
    root = "NativeTensor.Finish"
    obj = objects[root]["Finish.olean"]
    require(len(obj) == 64 and all(c in "0123456789abcdef" for c in obj), "invalid finish object digest")
    return dict(module=root, theorem=TARGETS[-1], statement="RiemannHypothesis",
                source="research/NativeTensorStep4/NativeTensor/Finish.lean",
                source_sha256=next(row["source"] for row in rows if row["module"] == root),
                olean_sha256=obj, axioms=AXIOMS, accepted_by=KERNELS, mathlib=r["mathlib"],
                compiler=r["tools"]["source"]["version"], judge=r["tools"]["judge"]["version"],
                nanoda_sha256=r["tools"]["judge"]["sha256"]["nanoda_bin"],
                comparator_sha256=r["comparator_log_sha256"], exports=r["exports"],
                roots=audits, shared_oai_declarations=len(shared), modules=len(rows), reused=0)


def reconstruct():
    build, inputs = plan()
    lock, sources, graph, _, stages = inputs
    with archive(S5) as z:
        data, rows, first, _ = check_modules(z, S5, sources, {m: graph[m] for m in stages["s5"]},
                                               build.REPORTS)
        comp = read(z, "build/compiled.json")
        require(comp["commit"] == S5["commit"] and comp["tree"] == S5["tree"] and
                comp["source_lock"] == lock["digest"] and comp["records"] == digest(data) and
                comp["modules"] == len(rows) == 1391, "initial S5 build")
    with archive(ORDERED) as z:
        r, rows, objects, audits, arithmetic = check_ordered(
            z, build, inputs, ORDERED, attempt=1, expected_reuse=1700, first=first)
        return dict(first=dict(**S5, modules=len(first), reused=0),
                    ordered=dict(**ORDERED, modules=len(rows), reused=r["reused"],
                                 records_by_run=Counter(row["run"] for row in rows)),
                    identical_s5_objects=len(first), roots=audits,
                    shared_oai_declarations=len(arithmetic), targets=r["statements"],
                    axioms=AXIOMS, accepted_by=KERNELS, mathlib=r["mathlib"],
                    compiler=comp["compiler"], judge=r["tools"]["judge"]["version"],
                    export_sha256={k: v["sha256"] for k, v in r["exports"].items()})


def verify():
    index = reconstruct()
    require((ARCHIVE / "index.json").read_bytes() ==
            (json.dumps(index, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode(),
            "archive index differs")
    for row in index["roots"]:
        print("PASS", row["root"], row["declarations"], "reachable declarations")
    print("Verified both archives, staged sources and saved verdicts. No kernel was rerun.")


if __name__ == "__main__":
    verify()

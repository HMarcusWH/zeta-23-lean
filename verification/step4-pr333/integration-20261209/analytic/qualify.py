#!/usr/bin/env python3
"""Qualify integrated analytic support on a fresh compact stage.

Stock, closure, alternate and repeat are separate commands. A stock result never
implies dependency-cache authentication, independent repetition or admission.
Use the unchanged qualify_s3_direct.sh preparation first; see README.md.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1]
REPO = VERIFY.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(VERIFY))
from checks import (AXIOMS, BINDER_FAILURE, BINDER_HELPER, TYPE_FAILURE, audit_graph,
                    check_negative, check_stock_log, exact_probe, require, sha256)
from qualify_shared import COMPILER, MATHLIB
from replay_successor import direct_elaboration_args, direct_elaboration_profile, tracked_inventory
from s3_direct import CONT, build_module

SCOPES = json.loads((HERE / "scopes.json").read_text())
COUNTS = {"s1": 25, "s2": 10, "gwin": 4, "family003-receiver": 1, "family003": 6,
          "s1-original": 8, "s2-original": 2, "gwin-original": 7}


def git(*args):
    return subprocess.check_output(["git", "-C", REPO, *args])


def identity():
    return {"head": git("rev-parse", "HEAD").decode().strip(),
            "tree": git("rev-parse", "HEAD^{tree}").decode().strip()}


def save(path, record):
    require(not path.exists(), f"refusing to overwrite receipt: {path}")
    path.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")


def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def scope(name):
    require(SCOPES["schema"] == "STEP4_ANALYTIC_SUPPLEMENTAL_SCOPES_V1", "scope schema")
    require(SCOPES["original_contract_units"] == 186 and SCOPES["supplier_promotions"] == 0,
            "scope authority changed")
    require(SCOPES["compiler"] == COMPILER and SCOPES["mathlib"] == MATHLIB, "scope epoch")
    require(set(SCOPES["scopes"]) == set(COUNTS), "scope population")
    s = SCOPES["scopes"][name]
    require(len(s["roots"]) == len({r["root"] for r in s["roots"]}) == COUNTS[name], "root population")
    require(len(s["fixtures"]) == len({f["module"] for f in s["fixtures"]}), "fixture population")
    if name.endswith("-original"):
        candidate = json.loads((VERIFY / "CANDIDATES.json").read_text())
        registered = {r["unit_id"]: r for r in candidate["units"]}
        contracts = json.loads((VERIFY / "CONTRACTS.json").read_text())["units"]
        owner = {"s1-original": "s1-n2", "s2-original": "s2-calibration", "gwin-original": "gwin"}[name]
        mandatory = {r["unit_id"] for r in contracts if r.get("support_release_required")
                     and r["owner"] == owner and registered[r["unit_id"]]["epoch"] == "compact"}
        require({r["registry_unit_id"] for r in s["roots"]} == mandatory, "mandatory original scope differs")
        for row in s["roots"]:
            r = registered[row["registry_unit_id"]]
            require(r["epoch"] == "compact" and (r["root"], r["expected"], r["file"]) ==
                    (row["root"], row["expected"], module_path(row["module"]).as_posix()), "frozen candidate mapping drift")
    for fixture in s["fixtures"]:
        data = (REPO / fixture["path"]).read_bytes()
        require(hashlib.sha256(data).hexdigest() == fixture["sha256"], "fixture differs from reviewed bytes")
        require(git("show", "HEAD:" + fixture["path"]) == data, "fixture differs from committed source")
        if fixture["freeze"]:
            git("merge-base", "--is-ancestor", fixture["freeze"], "HEAD")
            require(git("show", fixture["freeze"] + ":" + fixture["path"]) == data, "fixture freeze differs")
    return s


def inventory(stage, name):
    if name == "family003":
        from qualify_family003 import receiver_sources
        return receiver_sources(stage)
    return tracked_inventory(stage)


def clean_environment():
    # lake env constructs the search path from the staged configuration. An
    # inherited path could resolve an unrelated prebuilt project object first.
    require(not os.environ.get("LEAN_PATH"), "unset inherited LEAN_PATH before analytic qualification")


def source_identity(record, expected):
    require(all(record.get(key) == value for key, value in expected.items()),
            "source receipt head/tree does not match the current sealed source")


def command(stage, out, tag, argv, *, negative=None, kernel_reject=False):
    clean_environment()
    log = out / (tag + ".log")
    require(not log.exists(), f"refusing to replace command evidence: {log}")
    print("START", tag, flush=True)
    with log.open("xb") as stream:
        rc = subprocess.run([str(x) for x in argv], cwd=stage, stdout=stream, stderr=subprocess.STDOUT).returncode
    text = log.read_text(errors="replace")
    save(out / (tag + ".command.json"), {"argv": [str(x) for x in argv], "cwd": str(stage),
                                        "exit": rc, "log_sha256": sha256(log)})
    if kernel_reject:
        require(rc == 1 and "sorryAx" in text and "axiom" in text.lower()
                and "Your solution is okay!" not in text,
                "invalid proof export did not reach the forbidden-axiom rejection")
    elif negative:
        check_negative(rc, text, negative)
    else:
        require(rc == 0, f"{tag} exited {rc}; inspect {log}")
    print("PASS", tag, flush=True)
    return log


def lean(objects, *args):
    # Arguments, including paths, are positional, never interpolated into shell code.
    return ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', "_", objects, *args]


def compiler(stage, out):
    clean_environment()
    require((stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0", "compiler pin")
    version = command(stage, out, "compiler", ["lake", "env", "lean", "--version"]).read_text().strip()
    require(COMPILER in version, "compiler version/commit mismatch")
    rev = subprocess.check_output(["git", "-C", stage / ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    require(rev == MATHLIB, "Mathlib source pin")
    # This verifies the compiler's self-report and source pin. Authentication
    # of installed runtime and cached dependency objects remains a separate gate.
    return version, compiler_executable(stage)


def compiler_executable(stage):
    clean_environment()
    # This is the same lake environment and shell resolution as every direct
    # compilation, rather than a possibly different global lean executable.
    raw = subprocess.check_output(["lake", "env", "bash", "-c", "command -v lean"],
                                  cwd=stage, text=True).strip()
    path = Path(raw).resolve()
    require(path.is_file() and os.access(path, os.X_OK), "lake compiler executable missing")
    return {"path": str(path), "sha256": sha256(path)}


def build_imports(stage, out, tag, modules):
    out.mkdir()
    module = CONT + "IntegrationAnalytic" + tag
    path = stage / module_path(module)
    require(not path.exists(), "reserved temporary import module exists")
    path.write_text("".join(f"import {m}\n" for m in sorted(set(modules))))
    try:
        build_module(stage, out, module)
    finally:
        path.unlink()


def fixture_objects(stage, out, objects, s):
    imports = set()
    for row in s["fixtures"]:
        imports.update(re.findall(r"^import ([\w.]+)$", (REPO / row["path"]).read_text(), re.M))
    build_imports(stage, out / "fixture-dependencies", "FixtureImports", imports)
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    for row in s["fixtures"]:
        path = objects / module_path(row["module"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((REPO / row["path"]).read_bytes())
        command(stage, out, "fixture-" + row["module"], lean(objects,
            *direct_elaboration_args(path.as_posix(), profile), "--root=" + str(objects),
            "-o", path.with_suffix(".olean"), path))


def controls(stage, out, objects, name, s):
    imports = {"Lean", *(r["module"] for r in s["roots"]), *(r["module"] for r in s["fixtures"])}
    header = "".join(f"import {m}\n" for m in sorted(imports)) + BINDER_HELPER
    # Positive control must work before type/binder rejections count.
    base = header + '''
namespace AnalyticControl
def Expected : Prop := ∀ P : Prop, P → P
def Wrong : Prop := ∀ P : Prop, P → False
def Extra : Prop := True → Expected
def Implicit : Prop := ∀ {P : Prop}, P → P
theorem actual (P : Prop) (h : P) : P := h
end AnalyticControl
'''
    positive = out / "PositiveControl.lean"
    positive.write_text(base + exact_probe("AnalyticControl.actual", "AnalyticControl.Expected") +
                        "\n#print axioms AnalyticControl.actual\n")
    log = command(stage, out, "positive-control", lean(objects, positive))
    check_stock_log(log.read_text(), ["AnalyticControl.actual"])
    for expected, failure in (("Wrong", TYPE_FAILURE), ("Extra", TYPE_FAILURE), ("Implicit", BINDER_FAILURE)):
        path = out / ("Negative" + expected + ".lean")
        path.write_text(base + exact_probe("AnalyticControl.actual", "AnalyticControl." + expected))
        command(stage, out, "negative-" + expected.lower(), lean(objects, path), negative=failure)
    if name in {"s2", "s2-original"}:
        gen = load_module("integration_s2_generator", VERIFY / "s2-selected-consequences/generate_probes.py")
        for tag, (module, short, expression) in gen.NEGATIVE.items():
            if name == "s2-original" and tag == "ReversedViolation":
                continue
            path = out / ("NegativeS2" + tag + ".lean")
            expected = "S2NegativeExpected." + tag
            path.write_text(header + "\nopen Zeta23.OPICATerminal.Weighted Filter DirichletCharacter\n"
                + "noncomputable section\n" + f"def {expected} : Prop :=\n  "
                + expression.replace("\n", "\n  ") + "\n" + exact_probe(gen.S2 + short, expected))
            command(stage, out, "negative-s2-" + tag.lower(), lean(objects, path), negative=TYPE_FAILURE)
    if name == "gwin":
        path = out / "NegativeWrongSign.lean"
        path.write_text(header + '''
def AnalyticControl.WrongSign : Prop :=
  ∀ {v w z ε δ : ℝ}, w ≤ ε → z ≤ ε →
    |w - v| ≤ δ → |z - v| ≤ δ → |v| ≤ ε + δ
''' + exact_probe("Zeta23.Step4Compression.Analytic.GWIN.abs_le_of_opposite_diagonal_samples",
                  "AnalyticControl.WrongSign"))
        command(stage, out, "negative-wrong-sign", lean(objects, path), negative=TYPE_FAILURE)
    if name == "family003":
        path = out / "NegativePrincipalException.lean"
        path.write_text(header + '''
noncomputable section
def AnalyticControl.NoPrincipalException : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → _root_.DirichletCharacter.LFunction χ s ≠ 0
''' + exact_probe(s["roots"][0]["root"], "AnalyticControl.NoPrincipalException"))
        command(stage, out, "negative-principal-exception", lean(objects, path), negative=TYPE_FAILURE)


def validate_source_receipt(record):
    if record.get("integration_compatibility"):
        compatibility = load_module("analytic_compatibility", HERE / "compatibility/apply.py")
        compatibility.validate_link(record)


def stock(stage, out, source_receipt, name):
    clean_environment()
    s, ident = scope(name), identity()
    require(not out.exists(), "stock output must be a new directory")
    require(stage not in out.parents and out != stage, "evidence must be outside stage")
    original = json.loads(source_receipt.read_text())
    validate_source_receipt(original)
    source_identity(original, ident)
    require(original["sources"] == inventory(stage, name), "stage source inventory drift")
    require(not any((stage / ".lake/build").rglob("*.olean")), "fresh project outputs required")
    for row in s["roots"]:
        if row["module"] != "Family003Selector" and not row["module"].startswith("OAI."):
            path = module_path(row["module"])
            require((stage / path).read_bytes() == git("show", "HEAD:" + path.as_posix()), "candidate source differs")
    out.mkdir(parents=True)
    try:
        objects = out / "objects"
        objects.mkdir()
        version, compiler_file = compiler(stage, out)
        configuration = {p: sha256(stage / p) for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
        if name == "family003":
            import qualify_family003 as family
            require(family.expected_source() == (VERIFY / "expected/Family003Expected.lean").read_bytes(),
                    "Family003 independent definition sources changed")
        fixture_objects(stage, out, objects, s)  # all independent fixtures before candidate modules
        family_record = None
        if name == "family003":
            import qualify_family003 as family
            config, libraries, family_record = family.replay_config(stage, out)
            rellich = load_module("integration_rellich", HERE / "compatibility/rellich.py")
            effective_config = rellich.prepare(stage, out, config, libraries, family_record, ident)
            command(stage, out, "external-nonvanishing", ["lake", "--file", effective_config.name, "--fail-fast", "build",
                                                        "+" + family.PROOF_MODULE + ":olean"])
        mods = {r["module"] for r in s["roots"] if r["module"] != "Family003Selector"
                and not r["module"].startswith("OAI.")}
        if name == "family003":
            mods.add(family.CLOSED_RECEIVER)
        build_imports(stage, out / "candidate-dependencies", "CandidateImports", mods)
        if name == "family003":
            source = objects / "Family003Selector.lean"
            source.write_text(family.PROBE)
            command(stage, out, "family003-composition", lean(objects, "-j1", "--root=" + str(objects),
                    "-o", source.with_suffix(".olean"), source))
            family.verify_replay_sources(stage, config, libraries, family_record)
            rellich.verify(stage, out, config, libraries, family_record, ident)
        imports = {"Lean", *mods, *(r["module"] for r in s["roots"]), *(f["module"] for f in s["fixtures"])}
        probe = out / "ExactTypes.lean"
        probe.write_text("".join(f"import {m}\n" for m in sorted(imports)) + BINDER_HELPER + "\n".join(
            f"example : {r['expected']} := @{r['root']}\n" + exact_probe(r["root"], r["expected"])
            + f"\nset_option pp.universes false\n#print axioms {r['root']}\n" for r in s["roots"]))
        log = command(stage, out, "exact-types-binders-axioms", lean(objects, probe))
        axioms = check_stock_log(log.read_text(), [r["root"] for r in s["roots"]])
        controls(stage, out, objects, name, s)
        require(compiler_executable(stage) == compiler_file and subprocess.check_output(
            ["lake", "env", "lean", "--version"], cwd=stage, text=True).strip() == version,
            "compiler changed during stock qualification")
        require(original["sources"] == inventory(stage, name), "source changed during checks")
        require(configuration == {p: sha256(stage / p) for p in configuration}, "configuration changed")
        roots_objects = {}
        for row in s["roots"]:
            module = row["module"]
            obj = (objects if module == "Family003Selector" else stage / ".lake/build/lib/lean") / module_path(module).with_suffix(".olean")
            archive = Path("candidate-objects") / module_path(module).with_suffix(".olean")
            (out / archive).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, out / archive)
            roots_objects[module] = {"path": str(obj), "sha256": sha256(obj), "archive": archive.as_posix()}
        fixture_hashes = {r["module"]: sha256(objects / module_path(r["module"]).with_suffix(".olean")) for r in s["fixtures"]}
        save(out / "stock.json", {**ident, "schema": "STEP4_ANALYTIC_STOCK_V1", "scope": name,
            "status": "PASS_STOCK_EXACT_TYPES_BINDERS_AXIOMS_AND_CONTROLS", "roots": s["roots"],
            "compiler": version, "compiler_executable": compiler_file,
            "mathlib": MATHLIB, "stage": str(stage), "configuration": configuration,
            "source_receipt_path": str(source_receipt), "source_receipt_sha256": sha256(source_receipt),
            "scopes_sha256": sha256(HERE / "scopes.json"), "qualifier_sha256": sha256(Path(__file__)),
            "checks_sha256": sha256(HERE / "checks.py"), "fixtures": s["fixtures"],
            "fixture_object_sha256": fixture_hashes, "objects": roots_objects, "axioms": axioms,
            "probe_sha256": sha256(probe), "log_sha256": sha256(log),
            "upstream_receipt_sha256": sha256(out / "upstream.json") if family_record else None,
            "external_compatibility_sha256": sha256(out / "external-compatibility.json") if family_record else None,
            "external_compatibility_verifier_sha256": sha256(HERE / "compatibility/rellich.py") if family_record else None,
            "dependency_runtime_authentication": "SEPARATE_GATE", "dependency_closure": "NOT_RUN",
            "independent_repeat_qualified": False, "alternate_kernel_qualified": False,
            "proof_acceptance": False, "canonical_admission": False, "supplier_promotions": 0})
    except Exception as error:
        save(out / "failed.json", {**ident, "scope": name, "status": "FAILED_OR_BLOCKED",
                                   "error": str(error), "proof_acceptance": False})
        raise


def verify_stock(stage, out, name):
    clean_environment()
    s, ident = scope(name), identity()
    record = json.loads((out / "stock.json").read_text())
    require(record["schema"] == "STEP4_ANALYTIC_STOCK_V1" and record["scope"] == name
            and record["roots"] == s["roots"] and all(record[k] == v for k, v in ident.items()), "wrong stock scope/source")
    require(record["stage"] == str(stage), "wrong stage")
    require(record["scopes_sha256"] == sha256(HERE / "scopes.json")
            and record["qualifier_sha256"] == sha256(Path(__file__))
            and record["checks_sha256"] == sha256(HERE / "checks.py"), "verifier changed")
    source_receipt = Path(record["source_receipt_path"])
    require(sha256(source_receipt) == record["source_receipt_sha256"], "source receipt changed")
    original = json.loads(source_receipt.read_text())
    validate_source_receipt(original)
    source_identity(original, ident)
    require(original["sources"] == inventory(stage, name), "source drift")
    require(record["configuration"] == {p: sha256(stage / p) for p in record["configuration"]}, "configuration drift")
    require(compiler_executable(stage) == record["compiler_executable"]
            and subprocess.check_output(["lake", "env", "lean", "--version"], cwd=stage, text=True).strip()
            == record["compiler"], "compiler drift")
    require(subprocess.check_output(["git", "-C", stage / ".lake/packages/mathlib", "rev-parse", "HEAD"],
                                    text=True).strip() == MATHLIB, "Mathlib drift")
    require(sha256(out / "ExactTypes.lean") == record["probe_sha256"]
            and sha256(out / "exact-types-binders-axioms.log") == record["log_sha256"], "stock evidence drift")
    check_stock_log((out / "exact-types-binders-axioms.log").read_text(), [r["root"] for r in s["roots"]])
    for row in record["objects"].values():
        require(sha256(row["path"]) == row["sha256"] == sha256(out / row["archive"]), "candidate object changed")
    for fixture in s["fixtures"]:
        module = fixture["module"]
        path = out / "objects" / module_path(module)
        require(sha256(path) == fixture["sha256"] and sha256(path.with_suffix(".olean")) ==
                record["fixture_object_sha256"][module], "fixture source/object changed")
    if name == "family003":
        import qualify_family003 as family
        require(sha256(out / "upstream.json") == record["upstream_receipt_sha256"], "upstream receipt changed")
        work = stage / ".family003"
        libraries = {"OAI": work / "upstream/lean", **{root: work / pkg for pkg, root in family.PACKAGES.items()}}
        family.verify_replay_sources(stage, stage / "family003.toml", libraries, json.loads((out / "upstream.json").read_text()))
        require(sha256(out / "external-compatibility.json") == record["external_compatibility_sha256"]
                and sha256(HERE / "compatibility/rellich.py") == record["external_compatibility_verifier_sha256"],
                "external compatibility evidence/verifier changed")
        rellich = load_module("integration_rellich", HERE / "compatibility/rellich.py")
        rellich.verify(stage, out, stage / "family003.toml", libraries,
                       json.loads((out / "upstream.json").read_text()), ident)
    return record, s


def closure(stage, out, name):
    record, s = verify_stock(stage, out, name)
    require(not (out / "closure.json").exists(), "closure already recorded")
    objects = out / "objects"
    exporter = VERIFY / "Step4Closure.lean"
    command(stage, out, "closure-exporter", lean(objects, "--root=" + str(VERIFY), "-o",
                                               objects / "Step4Closure.olean", exporter))
    roots = [(r["root"], r["module"]) for r in s["roots"]]
    driver, graph = out / "Closure.lean", out / "closure.jsonl"
    driver.write_text("import Step4Closure\n" + "".join(f"import {m}\n" for m in sorted({m for _, m in roots}))
        + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
        + "  Step4Closure.exportClosure #[\n" + ",\n".join(f"    (`{r}, `{m})" for r, m in roots)
        + "\n  ] " + json.dumps(str(graph)) + "\n")
    command(stage, out, "closure-export", lean(objects, "--tstack=400000", driver))
    result = audit_graph(graph, roots, external=name == "family003")
    if name == "family003":
        upstream = json.loads((out / "upstream.json").read_text())
        external_modules = {m for m in result["source_origin_modules"]
                            if m.split(".", 1)[0] in {"OAI", "PrimeNumberTheoremAnd", "RellichKondrachov"}}
        require(external_modules <= set(upstream["source_sha256"]), "unregistered external proof origin")
    verify_stock(stage, out, name)
    save(out / "closure.json", {**identity(), "schema": "STEP4_ANALYTIC_CLOSURE_V1", "scope": name,
        "stock_sha256": sha256(out / "stock.json"), "exporter_sha256": sha256(exporter), **result,
        "proof_acceptance": False, "independent_repeat_qualified": False})


def verify_closure(stage, out, name):
    stock_record, s = verify_stock(stage, out, name)
    c = json.loads((out / "closure.json").read_text())
    require(c["head"] == stock_record["head"] and c["tree"] == stock_record["tree"] and c["scope"] == name
            and c["stock_sha256"] == sha256(out / "stock.json") and c["exporter_sha256"] == sha256(VERIFY / "Step4Closure.lean"),
            "closure source/driver mismatch")
    actual = audit_graph(out / "closure.jsonl", [(r["root"], r["module"]) for r in s["roots"]], external=name == "family003")
    require(all(c[k] == value for k, value in actual.items()), "closure receipt/graph mismatch")
    return stock_record, s


def alternate(stage, out, name):
    from qualify_shared_alternate import PRIMITIVES, check_markers
    record, s = verify_closure(stage, out, name)
    require(not (out / "alternate.json").exists(), "alternate already recorded")
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=stage, text=True).strip()
    os.environ["PATH"] = str(Path(prefix) / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["COMPARATOR_BWRAP"] = "/usr/bin/bwrap"
    command(stage, out, "alternate-preflight", ["bash", REPO / "verification/opica-native-terminal/checker-preflight.sh",
                                               out / "checker-preflight"])
    require((out / "checker-preflight/checker-preflight-pass.txt").read_text().strip() ==
            "NATIVE_CHECKER_PREFLIGHT_PASS", "missing real sandbox/checker preflight")
    objects, exports = out / "objects", {}
    aliases = [f"analytic_check_{i}" for i in range(len(s["roots"]))]
    config = out / "comparator.json"
    save(config, {"challenge_module": "AnalyticChallenge", "solution_module": "AnalyticSolution",
                  "theorem_names": aliases, "permitted_axioms": sorted(AXIOMS), "enable_nanoda": True})
    # Keep compressed exports in the evidence directory; hashes bind both bytes.
    with tempfile.TemporaryDirectory(prefix="analytic-kernel-", dir=stage.parent) as temp:
        work = Path(temp)
        for module, solution in (("AnalyticChallenge", False), ("AnalyticSolution", True),
                                 ("AnalyticInvalid", False)):
            imports = {f["module"] for f in s["fixtures"]}
            if solution:
                imports.update(r["module"] for r in s["roots"])
            path = objects / (module + ".lean")
            path.write_text("".join(f"import {m}\n" for m in sorted(imports)) + "\n".join(
                f"theorem {alias} : {r['expected']} := " + ("@" + r["root"] if solution else "by sorry")
                for alias, r in zip(aliases, s["roots"], strict=True)) + "\n")
            command(stage, out, module + "-build", lean(objects, "-j1", "--root=" + str(objects),
                                                       "-o", path.with_suffix(".olean"), path))
            target = work / (module + ".ndjson")
            log = out / (module + "-export.log")
            with target.open("xb") as stream, log.open("xb") as stderr:
                argv = ["lake", "env", "bash", "-c",
                        'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"', "_", str(objects),
                        module, "--", *aliases, *PRIMITIVES]
                rc = subprocess.run(argv, cwd=stage, stdout=stream, stderr=stderr).returncode
            require(rc == 0 and target.stat().st_size > 0, "alternate proof export failed")
            archive = out / (module + ".ndjson.gz")
            with target.open("rb") as source, gzip.open(archive, "wb") as compressed:
                while chunk := source.read(1024 * 1024):
                    compressed.write(chunk)
            exports[module] = {"source_sha256": sha256(path), "object_sha256": sha256(path.with_suffix(".olean")),
                               "export_sha256": sha256(target), "export_bytes": target.stat().st_size,
                               "archive_sha256": sha256(archive), "export_exit": rc, "log_sha256": sha256(log)}
        log = command(stage, out, "independent-kernels", ["lake", "comparator", "--config", config,
            "--challenge-from-export=" + str(work / "AnalyticChallenge.ndjson"),
            "--solution-from-export=" + str(work / "AnalyticSolution.ndjson")])
        check_markers(log.read_text())
        invalid_config = out / "comparator-invalid.json"
        save(invalid_config, {"challenge_module": "AnalyticChallenge", "solution_module": "AnalyticInvalid",
            "theorem_names": aliases, "permitted_axioms": sorted(AXIOMS), "enable_nanoda": True})
        invalid_log = command(stage, out, "invalid-export-rejection", ["lake", "comparator", "--config", invalid_config,
            "--challenge-from-export=" + str(work / "AnalyticChallenge.ndjson"),
            "--solution-from-export=" + str(work / "AnalyticInvalid.ndjson")], kernel_reject=True)
    verify_closure(stage, out, name)
    save(out / "alternate.json", {**identity(), "schema": "STEP4_ANALYTIC_ALTERNATE_V1", "scope": name,
        "stock_sha256": sha256(out / "stock.json"), "closure_sha256": sha256(out / "closure.json"),
        "config_sha256": sha256(config), "comparator_log_sha256": sha256(log), "exports": exports,
        "nanoda_accepted": True, "stock_kernel_accepted": True, "forbidden_axiom_preflight": "PASS",
        "invalid_export_control": "PASS", "invalid_export_log_sha256": sha256(invalid_log),
        "invalid_export_config_sha256": sha256(invalid_config),
        "proof_acceptance": False, "canonical_admission": False})


def repeat(first, second, result):
    a, b = [json.loads((d / "stock.json").read_text()) for d in (first, second)]
    require(first != second and a["stage"] != b["stage"], "repeat requires separate project stages and outputs")
    for d, r in ((first, a), (second, b)):
        verify_closure(Path(r["stage"]), d, r["scope"])
    require(json.loads(Path(a["source_receipt_path"]).read_text())["sources"] ==
            json.loads(Path(b["source_receipt_path"]).read_text())["sources"], "repeat effective source inventories differ")
    for key in ("head", "tree", "scope", "roots", "compiler", "mathlib", "configuration", "fixtures", "axioms",
                "scopes_sha256", "checks_sha256", "qualifier_sha256", "fixture_object_sha256"):
        require(a[key] == b[key], "repeat identity/result differs: " + key)
    require({k: v["sha256"] for k, v in a["objects"].items()} ==
            {k: v["sha256"] for k, v in b["objects"].items()}, "repeat object digests differ")
    require(a["compiler_executable"]["sha256"] == b["compiler_executable"]["sha256"],
            "repeat compiler executable digest differs")
    require(sha256(first / "closure.jsonl") == sha256(second / "closure.jsonl"), "repeat dependency graph differs")
    save(result, {"schema": "STEP4_ANALYTIC_FRESH_REPEAT_V1", "head": a["head"], "tree": a["tree"],
        "scope": a["scope"], "fresh_project_repeat": "PASS", "stock_receipts": [sha256(d / "stock.json") for d in (first, second)],
        "closure_receipts": [sha256(d / "closure.json") for d in (first, second)],
        "independent_dependency_runtime_authentication": "SEPARATE_GATE",
        "independent_repeat_qualified": False, "proof_acceptance": False, "canonical_admission": False})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    for mode in ("stock", "closure", "alternate"):
        p = commands.add_parser(mode)
        p.add_argument("scope", choices=COUNTS)
        p.add_argument("stage", type=Path)
        p.add_argument("out", type=Path)
        if mode == "stock":
            p.add_argument("--source-receipt", type=Path, required=True)
    p = commands.add_parser("repeat")
    p.add_argument("first", type=Path)
    p.add_argument("second", type=Path)
    p.add_argument("result", type=Path)
    args = parser.parse_args()
    if args.mode == "repeat":
        repeat(args.first.resolve(), args.second.resolve(), args.result.resolve())
    elif args.mode == "stock":
        stock(args.stage.resolve(), args.out.resolve(), args.source_receipt.resolve(), args.scope)
    else:
        globals()[args.mode](args.stage.resolve(), args.out.resolve(), args.scope)


if __name__ == "__main__":
    main()

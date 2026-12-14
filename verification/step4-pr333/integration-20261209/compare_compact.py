#!/usr/bin/env python3
"""Retain and compare two compact fresh-project executions without admission.

capture reads actual finished receipts and live objects, then retains only the
recorded objects under readback/. compare independently reparses the original
receipts/logs/graphs and retained objects on the aggregation host. These are
project-object repeats; neither cache acquisition nor matching artifacts is an
independent authenticated dependency rebuild. Unsupported receipt shapes fail.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PureWindowsPath
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parent
REPO = HERE.parents[2]
sys.path.insert(0, str(VERIFY))
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report
from closure_successor import AXIOMS
from qualify_shared_alternate import check_markers
from execution_identity import host_identity, different_hosts, validate_host

SCHEMA = "PR333_COMPACT_PROJECT_REPEAT_V2"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
COMPILER = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ANALYTIC = {"s1", "s1-original", "s2", "s2-original", "gwin", "gwin-original",
            "family003-receiver", "family003"}
GEOMETRY = {"generic", "scalar", "s34", "m55", "common-prefix", "m55-core", "selected-budget"}
SCOPES = ANALYTIC | GEOMETRY | {"s3-covariance", "s3-families", "selected-index"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args],
                                   env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})


def binding(repo):
    require(not git(repo, "diff", "--name-only", "HEAD"), "tracked source checkout is dirty")
    return {"head": git(repo, "rev-parse", "HEAD").decode().strip(),
            "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip()}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def module_path(name, extension=".olean"):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name), "invalid module name")
    return name.replace(".", "/") + extension


def safe_relative(path):
    p = Path(path)
    windows_path = PureWindowsPath(path)
    require(not p.anchor and not windows_path.anchor and ".." not in p.parts
            and ".." not in windows_path.parts and str(p) not in {"", "."}, "unsafe artifact path")
    return p


def exact_population(actual, expected, label):
    require(len(expected) == len(set(expected)) and bool(expected), "invalid expected root population")
    # Mapping inputs are module -> retained object metadata, not counters.
    # Count their iterated keys just as for every other root iterable.
    require(Counter(iter(actual)) == Counter(expected), "missing, duplicate or incorrect " + label)


def check_identity(record, ident):
    require(all(record.get(k) == v for k, v in ident.items()), "receipt source head/tree drift")


def check_axioms(log, roots, expected):
    reports = re.findall(r"(?m)^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log)
    exact_population(reports, roots, "axiom roots")
    got = {r: parse_axiom_report(r, log) for r in roots}
    require(all(a is not None and set(a) <= AXIOMS for a in got.values()), "missing or forbidden axiom report")
    require(got == expected, "axiom receipt differs from actual reports")
    return got


class Context:
    def __init__(self, repo, root, scope, *, stage=None, work=None, capture=False, ident=None):
        self.repo, self.root, self.scope = repo.resolve(), root.resolve(), scope
        self.ident = binding(self.repo) if ident is None else ident
        self.stage, self.work, self.capture = stage, work, capture
        self.readback = self.root / "readback"
        self.evidence, self.objects, self.sources = {}, {}, {}
        if capture:
            require(stage is not None and stage.is_dir(), "capture needs the actual live compact stage")
            require(not self.readback.exists(), "readback destination must be new")
            self.readback.mkdir(parents=True)
            self.manifest = None
        else:
            self.manifest = json.loads((self.readback / "manifest.json").read_bytes())
            require(self.manifest["schema"] == SCHEMA + "_CAPTURE" and self.manifest["scope"] == scope,
                    "unsupported capture schema/scope")
            check_identity(self.manifest, self.ident)
            require(self.manifest["verifier_sha256"] == digest(Path(__file__)), "capture verifier changed")
            validate_host(self.manifest["execution"])

    def file(self, relative, expected=None):
        rel = safe_relative(relative).as_posix()
        path = self.root / rel
        require(path.is_file() and path.resolve().is_relative_to(self.root), "missing or escaped evidence: " + rel)
        got = digest(path)
        require(expected is None or got == expected, "evidence digest drift: " + rel)
        self.evidence[rel] = got
        return path

    def record(self, relative, expected=None):
        return json.loads(self.file(relative, expected).read_bytes())

    def source(self, relative, expected=None, freeze=None):
        rel = safe_relative(relative).as_posix()
        raw = git(self.repo, "show", self.ident["head"] + ":" + rel)
        require((self.repo / rel).read_bytes() == raw, "source working bytes drift: " + rel)
        got = sha(raw)
        require(expected is None or got == expected, "source receipt differs from final head: " + rel)
        if freeze:
            require(subprocess.run(["git", "-C", str(self.repo), "merge-base", "--is-ancestor",
                                    freeze, self.ident["head"]], stdout=subprocess.DEVNULL).returncode == 0,
                    "fixture freeze is outside source ancestry")
            require(git(self.repo, "show", freeze + ":" + rel) == raw, "frozen fixture changed")
        self.sources[rel] = got
        return raw

    def object(self, key, expected, live=None):
        require(key not in self.objects, "repeated recorded object key")
        require(re.fullmatch(r"[0-9a-f]{64}", expected), "invalid object digest")
        relative = "readback/objects/" + expected
        target = self.root / relative
        if self.capture:
            require(live is not None and live.is_file() and digest(live) == expected,
                    "actual recorded object absent or changed: " + key)
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                try:
                    os.link(live, target)
                except OSError:
                    shutil.copyfile(live, target)
            require(digest(target) == expected, "object changed while retaining: " + key)
        else:
            require(self.manifest["objects"].get(key) == {"path": relative, "sha256": expected},
                    "missing or changed captured object: " + key)
            self.file(relative, expected)
            # Object payloads have a separate manifest, not ordinary log inputs.
            self.evidence.pop(relative)
        self.objects[key] = {"path": relative, "sha256": expected}

    def stage_object(self, key, expected, relative):
        live = self.stage / relative if self.capture else None
        self.object(key, expected, live)

    def local_object(self, key, expected, relative):
        self.object(key, expected, self.file(relative, expected))

    def graph(self, relative, roots, receipt, *, analytic=False, allowed=None, external=False):
        path = self.file(relative)
        expected = receipt["sha256"]
        with tempfile.TemporaryDirectory(prefix="compact-graph-readback-") as temp:
            plain = Path(temp) / "graph.jsonl"
            if path.suffix == ".gz":
                with gzip.open(path, "rb") as src, plain.open("wb") as dst:
                    shutil.copyfileobj(src, dst)
            else:
                plain = path
            require(digest(plain) == expected, "full closure graph digest drift")
            if analytic:
                checker = load("compact_analytic_graph", HERE / "analytic/checks.py")
                actual = checker.audit_graph(plain, roots, external=external)
            else:
                checker = load("compact_generic_graph", self.repo / "verification/s4-s34plus-integration/generic_replay.py")
                actual = checker.validate_graph(plain, roots, allowed)
            require(all(receipt.get(k) == v for k, v in actual.items()), "closure receipt differs from full graph")
            return actual

    def commands(self, directory, required=(), *, tag_key="label"):
        rows = self.record(directory + "/commands.json")
        labels = [r[tag_key] for r in rows]
        require(len(labels) == len(set(labels)), "duplicate command evidence")
        for row in rows:
            label = row[tag_key]
            self.file(directory + "/" + label + ".log", row["log_sha256"])
        for label in required:
            require(labels.count(label) == 1 and rows[labels.index(label)]["exit_code"] == 0,
                    "missing/failed required command: " + label)
        return {row[tag_key]: row for row in rows}

    def finish(self, normalized):
        normalized.update({**self.ident, "scope": self.scope, "source_files": self.sources,
                           "object_hashes": {k: v["sha256"] for k, v in self.objects.items()},
                           "dependency_rebuild": "NOT_ESTABLISHED_CACHE_OBJECTS_UNAUTHENTICATED",
                           "proof_acceptance": False, "scientific_admission": False, "supplier_promotions": 0})
        if self.capture:
            record = {"schema": SCHEMA + "_CAPTURE", **self.ident, "scope": self.scope,
                      "verifier_sha256": digest(Path(__file__)), "objects": self.objects,
                      "evidence": self.evidence, "normalized": normalized,
                      "execution": {**host_identity(), "stage": str(self.stage.resolve()),
                                    "work": str(self.work.resolve()) if self.work else None,
                                    "run_id": os.getenv("GITHUB_RUN_ID"), "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT")},
                      "proof_acceptance": False}
            (self.readback / "manifest.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
            return record
        require(self.manifest["objects"] == self.objects, "captured object denominator differs")
        require(self.manifest["evidence"] == self.evidence, "captured evidence population/digests differ")
        require(self.manifest["normalized"] == normalized, "capture report differs from actual readback")
        return self.manifest


def adopted_fixture_revisions(c, spec):
    """Reauthenticate original and published fixture bytes on capture and readback."""
    if c.scope not in {"s1-original", "s2-original", "gwin-original"}:
        return {}
    path = "verification/step4-pr333/r3-integration-20261210/gwin_original.py"
    c.source(path)
    driver = load("compact_original_provenance", c.repo / path)
    prefix = "gamma" if c.scope == "gwin-original" else "weighted"
    actual = c.record(f"proof/{prefix}-original-successor-provenance.json")
    with tempfile.TemporaryDirectory() as work:
        receipt = Path(work) / "authenticated.json"
        driver.main(["authenticate", "--scope", c.scope, "--out", str(receipt)])
        expected = json.loads(receipt.read_bytes())
    check_identity(expected, c.ident)
    # The aggregation runner may have a different absolute checkout path.
    proof = expected["provenance"]
    original = actual["provenance"]["source"]["path"]
    require(Path(original).is_absolute(), "invalid original checkout path")
    local = proof["source"]["path"]
    proof["source"]["path"] = proof["fixture_root"] = original
    proof["object_counts_by_repository"] = {original: proof["object_counts_by_repository"][local]}
    require(actual == expected and spec == expected.get("scope_snapshot", proof["scope_snapshot"]),
            "original fixture provenance differs from fresh authentication")
    revisions = {}
    for row in proof["successor_provenance"]:
        if row["repairs"] and any(f["path"] == row["path"] for f in spec["fixtures"]):
            revisions[row["path"]] = row["repairs"][-1]["published_commit"]
    return revisions


def check_analytic_overlay(c, receipt_sha256):
    """Authenticate both compact proof changes on the build and comparison hosts."""
    prefix = "verification/step4-pr333/integration-20261209/analytic/compatibility/"
    c.source(prefix + "apply.py")
    overlay = load("compact_analytic_overlay", c.repo / prefix / "apply.py")
    c.source(prefix + "manifest.json", overlay.MANIFEST_SHA256)
    _, manifest = overlay.manifest_bytes()
    for name, expected in manifest["patches"].items():
        c.source(prefix + name, expected)
    predecessor = c.file("weighted-compatibility/source-before.json")
    c.file("preparation/s3-source.json", digest(predecessor))
    source = c.record("weighted-compatibility/source-effective.json", receipt_sha256)
    check_identity(source, c.ident)
    overlay.validate_link(source, predecessor)
    for row in manifest["rows"]:
        path = row["path"]
        raw = c.source(path, row["before_sha256"])
        effective = overlay.transform(raw, manifest, path)
        require(sha(effective) == source["sources"][path], "effective analytic source differs")
        if c.capture:
            require((c.stage / path).read_bytes() == effective, "live analytic source differs")
    return source


def analytic(c):
    specs = json.loads(c.source("verification/step4-pr333/integration-20261209/analytic/scopes.json"))
    spec = specs["scopes"][c.scope]
    checker = load("compact_analytic_checks", HERE / "analytic/checks.py")
    r = c.record("proof/stock.json")
    check_identity(r, c.ident)
    require(r["schema"] == "STEP4_ANALYTIC_STOCK_V1" and r["scope"] == c.scope and
            r["roots"] == spec["roots"] and r["fixtures"] == spec["fixtures"], "analytic root/fixture routing differs")
    require(r["mathlib"] == MATHLIB and COMPILER in r["compiler"] and r["proof_acceptance"] is False,
            "analytic compiler/admission profile differs")
    for key, path in (("scopes_sha256", "analytic/scopes.json"), ("checks_sha256", "analytic/checks.py"),
                      ("qualifier_sha256", "analytic/qualify.py")):
        c.source("verification/step4-pr333/integration-20261209/" + path, r[key])
    source = check_analytic_overlay(c, r["source_receipt_sha256"])
    roots = [row["root"] for row in spec["roots"]]
    log = c.file("proof/exact-types-binders-axioms.log", r["log_sha256"]).read_text()
    require(checker.check_stock_log(log, roots) == r["axioms"], "analytic actual root reports differ")
    imports = {"Lean", *(x["module"] for x in spec["roots"]), *(x["module"] for x in spec["fixtures"])}
    if c.scope == "family003":
        family = load("compact_family003_profile", VERIFY / "qualify_family003.py")
        imports.add(family.CLOSED_RECEIVER)
    expected_probe = "".join("import " + m + "\n" for m in sorted(imports)) + checker.BINDER_HELPER + "\n".join(
        f"example : {x['expected']} := @{x['root']}\n" + checker.exact_probe(x["root"], x["expected"])
        + f"\nset_option pp.universes false\n#print axioms {x['root']}\n" for x in spec["roots"])
    require(c.file("proof/ExactTypes.lean", r["probe_sha256"]).read_text() == expected_probe,
            "analytic probe differs from independently selected expectations")
    command_rows = {}
    for path in sorted((c.root / "proof").glob("*.command.json")):
        row = c.record(path.relative_to(c.root).as_posix())
        tag = path.name.removesuffix(".command.json")
        c.file("proof/" + tag + ".log", row["log_sha256"])
        command_rows[tag] = row
    for tag in ("positive-control", "exact-types-binders-axioms", "closure-exporter", "closure-export", "independent-kernels"):
        require(tag in command_rows and command_rows[tag]["exit"] == 0, "missing/failed analytic command: " + tag)
    for tag, diagnostic in (("negative-wrong", checker.TYPE_FAILURE), ("negative-extra", checker.TYPE_FAILURE),
                            ("negative-implicit", checker.BINDER_FAILURE)):
        checker.check_negative(command_rows[tag]["exit"], c.file("proof/" + tag + ".log").read_text(), diagnostic)
    adopted = adopted_fixture_revisions(c, spec)
    for fixture in spec["fixtures"]:
        c.source(fixture["path"], fixture["sha256"], adopted.get(fixture["path"], fixture["freeze"]))
        c.file("proof/objects/" + module_path(fixture["module"], ".lean"), fixture["sha256"])
        c.local_object("fixture/" + fixture["module"], r["fixture_object_sha256"][fixture["module"]],
                       "proof/objects/" + module_path(fixture["module"]))
    exact_population(r["objects"], sorted({row["module"] for row in spec["roots"]}), "analytic object modules")
    for name, item in sorted(r["objects"].items()):
        if item.get("archive"):
            c.local_object("candidate/" + name, item["sha256"], "proof/" + item["archive"])
        else:
            c.object("candidate/" + name, item["sha256"], Path(item["path"]) if c.capture else None)
        if name.startswith(("Zeta23.", "Zeta23Arithmetic.")):
            c.source(module_path(name, ".lean"))
    closure = c.record("proof/closure.json")
    check_identity(closure, c.ident)
    require(closure["scope"] == c.scope and closure["stock_sha256"] == digest(c.root / "proof/stock.json"),
            "analytic closure source differs")
    c.source("verification/step4-pr333/Step4Closure.lean", closure["exporter_sha256"])
    graph = c.graph("proof/closure.jsonl", [(x["root"], x["module"]) for x in spec["roots"]], closure,
                    analytic=True, external=c.scope == "family003")
    external_sources = None
    if c.scope == "family003":
        upstream = c.record("proof/upstream.json", r["upstream_receipt_sha256"])
        external = c.record("proof/external-compatibility.json", r["external_compatibility_sha256"])
        check_identity(external, c.ident)
        c.source("verification/step4-pr333/integration-20261209/analytic/compatibility/rellich.py",
                 r["external_compatibility_verifier_sha256"])
        port = load("compact_rellich", HERE / "analytic/compatibility/rellich.py")
        c.source("verification/step4-pr333/integration-20261209/analytic/compatibility/rellich-manifest.json",
                 external["manifest_sha256"])
        c.source("verification/step4-pr333/integration-20261209/analytic/compatibility/" + port.FREQUENCY_MANIFEST,
                 external["frequency_manifest_sha256"])
        c.source("verification/step4-pr333/integration-20261209/analytic/compatibility/" + port.GLOBAL_ENCODING_MANIFEST,
                 external["global_encoding_manifest_sha256"])
        c.source("verification/step4-pr333/integration-20261209/analytic/compatibility/" + port.ROW_CAPS_MANIFEST,
                 external["row_caps_manifest_sha256"])
        # Retain every authenticated manifest in the independent capture,
        # including the historical V5-V9 transitions and the V10 consumers.
        for name, field in (
            (port.SMOOTH_TESTS_MANIFEST, "smooth_tests_manifest_sha256"),
            (port.CUSP_HEIGHT_MANIFEST, "cusp_height_manifest_sha256"),
            (port.COMPACT_ENERGY_MANIFEST, "compact_energy_manifest_sha256"),
            (port.SEED_HEIGHT_MANIFEST, "seed_height_manifest_sha256"),
            (port.CONJUGATE_CUSP_MANIFEST, "conjugate_cusp_manifest_sha256"),
            (port.KUBOTA_CHARACTER_MANIFEST, "kubota_character_manifest_sha256"),
            (port.QUASI_CONSUMERS_MANIFEST, "quasi_consumers_manifest_sha256"),
            (port.SINGLETON_CONTINUATION_MANIFEST, "singleton_continuation_manifest_sha256"),
        ):
            c.source("verification/step4-pr333/integration-20261209/analytic/compatibility/" + name,
                     external[field])
        expected = port.external_receipt(upstream, c.ident)
        require(external == expected and r["upstream_receipt_sha256"] == expected["original_upstream_receipt_sha256"]
                and r["external_compatibility_sha256"] == sha(port.record_bytes(expected)),
                "Family003 effective source history differs")
        external_sources = expected["effective_source_sha256"]
        c.file("proof/family003-original.toml", expected["original_config_sha256"])
        c.file("proof/family003-effective.toml", expected["effective_config_sha256"])
        row = command_rows["external-nonvanishing"]
        require(row["exit"] == 0 and row["cwd"] == r["stage"] and row["argv"] ==
                ["lake", "--file", "family003-integration.toml", "--fail-fast", "build", "+" + family.PROOF_MODULE + ":olean"],
                "wrong Family003 external build command")
    alt = c.record("proof/alternate.json")
    check_identity(alt, c.ident)
    require(alt["schema"] == "STEP4_ANALYTIC_ALTERNATE_V1" and alt["scope"] == c.scope and
            alt["stock_sha256"] == digest(c.root / "proof/stock.json") and
            alt["closure_sha256"] == digest(c.root / "proof/closure.json") and
            alt["nanoda_accepted"] is True and alt["stock_kernel_accepted"] is True and
            alt["invalid_export_control"] == "PASS", "analytic alternate evidence incomplete")
    config = c.record("proof/comparator.json", alt["config_sha256"])
    require(config["theorem_names"] == ["analytic_check_" + str(i) for i in range(len(roots))] and
            config["enable_nanoda"] is True and set(config["permitted_axioms"]) == AXIOMS,
            "analytic comparator root population differs")
    check_markers(c.file("proof/independent-kernels.log", alt["comparator_log_sha256"]).read_text())
    negative = c.file("proof/invalid-export-rejection.log", alt["invalid_export_log_sha256"]).read_text()
    require(command_rows["invalid-export-rejection"]["exit"] == 1 and "sorryAx" in negative and
            "axiom" in negative.lower() and "Your solution is okay!" not in negative, "invalid export control did not reject")
    c.record("proof/comparator-invalid.json", alt["invalid_export_config_sha256"])
    exact_population(alt["exports"], ["AnalyticChallenge", "AnalyticSolution", "AnalyticInvalid"], "analytic exports")
    for name, export in alt["exports"].items():
        imports = {f["module"] for f in spec["fixtures"]}
        solution = name == "AnalyticSolution"
        if solution:
            imports.update(x["module"] for x in spec["roots"])
        wrapper = "".join("import " + m + "\n" for m in sorted(imports)) + "\n".join(
            f"theorem analytic_check_{i} : {x['expected']} := " + ("@" + x["root"] if solution else "by sorry")
            for i, x in enumerate(spec["roots"])) + "\n"
        require(c.file("proof/objects/" + name + ".lean", export["source_sha256"]).read_text() == wrapper,
                "analytic alternate wrapper does not export the registered roots")
        c.local_object("export/" + name, export["object_sha256"], "proof/objects/" + name + ".olean")
        archive = c.file("proof/" + name + ".ndjson.gz", export["archive_sha256"])
        with gzip.open(archive, "rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == export["export_sha256"], "analytic export payload changed")
        c.file("proof/" + name + "-export.log", export["log_sha256"])
        require(export["export_exit"] == 0 and export["export_bytes"] > 0, "incomplete analytic export")
    return {"roots": spec["roots"], "compiler": r["compiler"], "compiler_sha256": r["compiler_executable"]["sha256"],
            "mathlib": MATHLIB, "effective_source_inventory": source["sources"], "configuration": r["configuration"],
            "axioms": r["axioms"], "graphs": {"all": graph}, "external_sources": external_sources,
            "exact_types": "PASS", "binders": "PASS",
            "closure": "PASS_COMPLETE_FOUR_CHANNELS", "alternate": "PASS_RETAINED_EXPORTS_AND_ACTUAL_KERNEL_LOGS"}


def geometry_alternate(c, stock, rows):
    a = c.record("alternate/receipt.json")
    check_identity(a, c.ident)
    require(a["status"] == "PASS_NANODA_AND_DEFAULT_WITH_NEGATIVE_EXPORT" and a["alternate_kernel"] == "PASS" and
            a["stock_receipt_sha256"] == digest(c.root / "proof/receipt.json") and
            a["scope"] == stock["scope"] and a["root_count"] == len(rows), "geometry alternate receipt incomplete")
    commands = c.commands("alternate", ("nanoda-and-default", "sandbox-preflight", "compile-GeometryChallenge",
                                            "compile-GeometrySolution", "compile-GeometryInvalid"))
    check_markers(c.file("alternate/nanoda-and-default.log").read_text())
    text = c.file("alternate/forbidden-axiom-negative-export.log").read_text()
    require(commands["forbidden-axiom-negative-export"]["exit_code"] == 1 and "sorryAx" in text and
            "axiom" in text.lower() and "Your solution is okay!" not in text, "geometry negative export not rejected")
    comparator = stock["comparator"]
    if c.scope == "generic":
        fixture_modules = ["S4GenericExpected", "QuotientCompatibilityExpected"]
    else:
        profile = load("compact_geometry_alternate_profile", HERE / "geometry/qualify.py")
        fixture_modules = [profile.SCOPES[c.scope]["fixture_module"]]
    aliases = ["pr333_geometry_" + c.scope.replace("-", "_") + "_" + str(i) for i in range(len(rows))]
    require(comparator["aliases"] == aliases, "geometry actual root aliases differ")
    for name, value in comparator["files"].items():
        c.file("proof/" + name, value)
        c.file("alternate/" + name, value)
    for name in ("GeometryChallenge", "GeometrySolution", "GeometryInvalid"):
        solution = name == "GeometrySolution"
        lines = ["import " + m for m in fixture_modules]
        if solution:
            lines += ["import " + m for m in sorted({x[1] for x in rows})]
        lines += [f"theorem {alias} : {expected} := " + ("@" + root if solution else "by sorry")
                  for alias, (root, _, expected) in zip(aliases, rows, strict=True)]
        require(c.file("alternate/" + name + ".lean").read_text() == "\n".join(lines) + "\n",
                "geometry alternate wrapper differs from registered roots")
    config = c.record("alternate/comparator.json")
    require(config["theorem_names"] == comparator["aliases"] and len(comparator["aliases"]) == len(rows) and
            len(set(comparator["aliases"])) == len(rows) and config["enable_nanoda"] is True and
            set(config["permitted_axioms"]) == AXIOMS, "geometry exported root population differs")
    for name in ("GeometryChallenge", "GeometrySolution", "GeometryInvalid"):
        rel = name + ".ndjson"
        c.file("alternate/" + rel, a["exports"][rel])
        require(commands["export-" + name]["exit_code"] == 0 and
                commands["export-" + name]["stdout_sha256"] == a["exports"][rel], "geometry export command differs")
    return "PASS_RETAINED_EXPORTS_AND_ACTUAL_KERNEL_LOGS"


def geometry(c):
    driver = load("compact_geometry_driver", HERE / "geometry/qualify.py")
    r = c.record("proof/receipt.json")
    check_identity(r, c.ident)
    spec = driver.SCOPES[c.scope]
    rows = [[root, mod, spec["fixture_namespace"] + expected] for root, mod, expected in spec["rows"]]
    require(r["scope"] == c.scope and r["rows"] == rows and r["root_count"] == len(rows) and
            r["status"] == "PASS_STOCK_EXACT_AXIOMS_CLOSURE_FRESH" and r["fresh_stock_kernel"] == "PASS" and
            r["proof_acceptance"] is False and r["preexisting_project_objects"] == 0,
            "geometry stock receipt/denominator incomplete")
    require(COMPILER in r["compiler"] and r["package_source_revisions"]["mathlib"] == MATHLIB, "geometry epoch differs")
    for name, info in r["sources"].items():
        c.source(name, info["sha256"])
    c.source(spec["fixture"], freeze=spec["freeze"])
    if c.scope == "s34":
        compatibility_path = driver.REL + "fixture_compatibility.py"
        c.source(compatibility_path)
        compatibility = load("compact_geometry_fixture_compatibility", c.repo / compatibility_path)
        expected_compatibility = {}
        for path, cfg in compatibility.FIXTURES.items():
            original = c.source(path, freeze=cfg["freeze"])
            staged, transition = compatibility.materialize(path, original)
            expected_compatibility[path] = transition
            require(r["staged_source_hashes"].get(transition["stage_path"]) == transition["staged_sha256"],
                    "S34 fixture effective source differs from authenticated notation repair")
            c.stage_object("fixture-source/" + transition["stage_path"], sha(staged), transition["stage_path"])
        require(r.get("fixture_compatibility") == expected_compatibility,
                "S34 fixture compatibility receipt differs")
    else:
        require(not r.get("fixture_compatibility"), "unexpected fixture compatibility for geometry scope")
    src = c.record("preparation/s3-source.json", r["source_receipt_sha256"])
    check_identity(src, c.ident)
    commands = c.commands("proof", ("exact-types-binders-axioms", "four-channel-closure", "fresh-stock-kernel", "control-positive"))
    log = c.file("proof/exact-types-binders-axioms.log").read_text()
    require(driver.exact_reports(log, [x[0] for x in rows], MARKER, "S34_BINDER_SIGNATURE_PASS") ==
            r["binder_signatures"], "geometry actual binder reports differ")
    check_axioms(log, [x[0] for x in rows], r["axioms"])
    for tag, marker in (("control-wrong-proposition", "M27 exact elaborated type mismatch"),
                        ("control-implicit-binder", "S34_BINDER_MISMATCH"),
                        ("control-independent-extra-witness", "M27 exact elaborated type mismatch")):
        require(commands[tag]["exit_code"] == 1 and marker in c.file("proof/" + tag + ".log").read_text(),
                "geometry comparator negative is missing")
    prefix = ".lake/build/lib/lean/"
    required = {prefix + module_path(x[1]) for x in rows} | {prefix + module_path(spec["fixture_module"])}
    require(required <= set(r["object_hashes"]), "missing actual geometry root/fixture object")
    for name, value in r["object_hashes"].items():
        require(name.startswith(prefix), "unexpected geometry object path")
        c.stage_object("project/" + name.removeprefix(prefix), value, name)
    graph = c.graph("proof/dependency-closure.jsonl.gz", [(x[0], x[1]) for x in rows], r["closure"],
                    allowed=r["closure"]["allowed_project_modules"])
    if c.scope == "s34":
        diagnostic = c.record("proof/s34-original-source-comparison.json")
        require(diagnostic["status"] == "PASS_SOURCE_COMPARISON_ORIGINAL_OBLIGATION_OPEN" and
                diagnostic["original_literal_comparison"] == "EXACT_TYPE_MISMATCH_NOT_A_MATHEMATICAL_COUNTEREXAMPLE" and
                diagnostic["original_contract_discharge"] == [] and diagnostic["proof_acceptance"] is False,
                "S34.08 diagnostic was promoted")
        c.file("proof/S34OriginalSourceComparison.lean", diagnostic["probe_sha256"])
    return {"roots": rows, "compiler": r["compiler"], "compiler_sha256": r["compiler_binary_sha256"],
            "mathlib": MATHLIB, "effective_source_inventory": r["staged_source_hashes"],
            "configuration": r["configuration_sha256"], "axioms": r["axioms"], "graphs": {"all": graph},
            "exact_types": "PASS", "binders": "PASS", "closure": "PASS_COMPLETE_FOUR_CHANNELS",
            "alternate": geometry_alternate(c, r, rows)}


def generic(c):
    driver = load("compact_generic_driver", c.repo / "verification/s4-s34plus-integration/generic_replay.py")
    geo = load("compact_geometry_generic", HERE / "geometry/qualify.py")
    r = c.record("proof/receipt.json")
    check_identity(r, c.ident)
    rows = [[driver.PREFIX + n, m, "S4GenericExpected." + e] for n, e, m in driver.ROWS]
    rows += [[driver.PREFIX + n, driver.PREFIX + "ValuationQuotientCompatibility",
              "S4S34PlusIntegrationExpected.QuotientCompatibility." + e] for n, e in
             (("exists_irredundant_span_modulo", "Extraction"), ("independent_of_irredundant_span_modulo", "Independence"),
              ("exists_irredundant_quotient_pivot_matrix", "ScalarMatrix"))]
    require(r["scope"] == "s4-canonical-9-and-compatibility-3" and
            r["status"] == "PASS_TWELVE_STOCK_EXACT_CLOSURE_FRESH_REPEAT" and r["rows"] == rows and
            r["root_count"] == 12 and r["proof_acceptance"] is False, "generic twelve-root wrapper incomplete")
    c.source("verification/s4-s34plus-integration/generic_replay.py", r["runner"]["sha256"])
    c.source("verification/step4-pr333/integration-20261209/geometry/qualify.py", r["central_runner"]["sha256"])
    runs = []
    for i in (1, 2):
        folder = "proof/run-" + str(i)
        one = c.record(folder + "/receipt.json", r["receipt_sha256"]["run-" + str(i)])
        require(one["source_commit"] == c.ident["head"] and one["source_tree"] == c.ident["tree"] and
                one["status"] == "PASS_LOCAL_STOCK_EXACT_CLOSURE_FRESH" and
                one["compatibility"]["status"] == "PASS_STOCK_EXACT_BINDERS_AXIOMS_CLOSURE" and
                one["inherited_project_objects"] == 0 and one["mathlib"] == MATHLIB and COMPILER in one["compiler"],
                "generic inner run incomplete or wrong source")
        for name, info in one["source_inventory"].items():
            c.source(name, info["sha256"])
        c.commands(folder, ("exact-types-binders-axioms", "compatibility-types-binders-axioms",
                           "actual-four-channel-closure", "compatibility-four-channel-closure",
                           "fresh-kernel-GenericSupportChecks", "fresh-kernel-QuotientCompatibilityChecks"), tag_key="tag")
        log = c.file(folder + "/exact-types-binders-axioms.log").read_text()
        geo.exact_reports(log, [x[0] for x in rows[:9]], MARKER, "GENERIC_BINDER_SIGNATURE_PASS")
        check_axioms(log, [x[0] for x in rows[:9]], one["axioms"])
        log = c.file(folder + "/compatibility-types-binders-axioms.log").read_text()
        geo.exact_reports(log, [x[0] for x in rows[9:]], MARKER, "GENERIC_BINDER_SIGNATURE_PASS")
        check_axioms(log, [x[0] for x in rows[9:]], one["compatibility"]["axioms"])
        required = {module_path(x[1]) for x in rows} | {"S4GenericExpected.olean", "QuotientCompatibilityExpected.olean"}
        require(required <= set(one["objects"]), "missing generic root/fixture object")
        for name, value in one["objects"].items():
            live = c.work / ("run-" + str(i)) / "objects" / safe_relative(name) if c.capture and c.work else None
            c.object("run-" + str(i) + "/" + name, value, live)
        graphs = {
            "canonical": c.graph(folder + "/dependency-closure.jsonl.gz", [(x[0], x[1]) for x in rows[:9]],
                                 one["closure"], allowed=driver.MODULES),
            "compatibility": c.graph(folder + "/compatibility-closure.jsonl.gz", [(x[0], x[1]) for x in rows[9:]],
                                     one["compatibility"]["closure"], allowed=[*driver.MODULES, rows[9][1]])}
        runs.append({"graphs": graphs, "objects": one["objects"], "compiler": one["compiler"],
                     "compiler_sha256": one["compiler_sha256"], "sources": one["source_inventory"],
                     "axioms": {**one["axioms"], **one["compatibility"]["axioms"]}})
    require(runs[0] == runs[1], "generic internal fresh runs differ")
    return {"roots": rows, "compiler": runs[0]["compiler"], "compiler_sha256": runs[0]["compiler_sha256"],
            "mathlib": MATHLIB, "effective_source_inventory": runs[0]["sources"],
            "axioms": runs[0]["axioms"], "graphs": runs[0]["graphs"], "exact_types": "PASS", "binders": "PASS",
            "closure": "PASS_COMPLETE_FOUR_CHANNELS", "alternate": geometry_alternate(c, r, rows)}


def check_selected_interface(c, driver, source, receipt, stock):
    binding = driver.interface_binding(c.ident["head"])
    require(receipt["interface_source_baseline"] == driver.BASE and
            receipt["interface_binding"] == binding and stock["baseline"] == driver.CARRIER_REVISION,
            "selected-index interface history differs")
    for module, revision in ((driver.PREFIX, driver.CARRIER_REVISION), (driver.DISPLACEMENT, driver.BASE)):
        path = module_path(module, ".lean")
        expected = binding["files"][path]["effective_sha256"]
        require(source["sources"][path] == expected, "selected-index staged interface differs")
        c.source(path, expected, revision)


def historical(c):
    source = c.record("preparation/s3-source.json")
    check_identity(source, c.ident)
    if c.scope.startswith("s3-"):
        driver = load("compact_s3_supplement", VERIFY / "qualify_s3_source_joins.py")
        group = c.scope.removeprefix("s3-")
        spec = driver.SPECS[group]
        r = c.record("proof/supplemental-stock.json")
        check_identity(r, c.ident)
        require(r["group"] == group and r["roots"] == spec["roots"] and
                r["status"] == "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL" and r["proof_authority"] is False and
                r["dependency_closure"] == r["alternate_kernel"] == "PENDING", "S3 supplemental receipt differs")
        require(r["mathlib"] == MATHLIB and COMPILER in r["compiler"], "S3 compiler epoch differs")
        fixture = "verification/step4-pr333/expected/" + spec["fixture"] + ".lean"
        c.source(fixture, r["fixture_sha256"], spec["freeze"])
        c.source(module_path(spec["module"], ".lean"))
        c.file("proof/source/" + module_path("Step4PR333Expected." + spec["fixture"], ".lean"), r["fixture_sha256"])
        c.stage_object("candidate/" + spec["module"], r["module_olean_sha256"],
                       ".lake/build/lib/lean/" + module_path(spec["module"]))
        c.local_object("fixture/" + spec["fixture"], r["fixture_olean_sha256"],
                       "proof/objects/" + module_path("Step4PR333Expected." + spec["fixture"]))
        log = c.file("proof/rigid-and-axioms.log", r["positive_log_sha256"]).read_text()
        require(log.count(MARKER) == len(spec["roots"]), "missing S3 actual exact-type report")
        check_axioms(log, spec["roots"], r["axioms"])
        imports = "import Lean\nimport Step4PR333Expected." + spec["fixture"] + "\nimport " + spec["module"] + "\n"
        probes = []
        if group == "families":
            probes.append("example : " + driver.S3 + "exists_family_covolumeSq_le_via_projected_coverage_direct_target = " +
                          spec["expected"] + " := rfl\n")
        for name in spec["roots"]:
            probes.append("example : " + spec["expected"] + " := @" + name + "\n" +
                          challenge(name, spec["expected"]) + "\n#print axioms " + name + "\n")
        require(c.file("proof/Positive.lean").read_text() == imports + "\n".join(probes),
                "S3 probe differs from preserved independent expectations")
        neg = c.file("proof/negative-control.log", r["negative_log_sha256"]).read_text()
        require(r["negative_exit_code"] == 1 and "M27 exact elaborated type mismatch" in neg and MARKER not in neg,
                "S3 negative did not reach rigid comparison")
        return {"roots": [[n, spec["module"], spec["expected"]] for n in spec["roots"]],
                "compiler": r["compiler"], "mathlib": MATHLIB, "effective_source_inventory": source["sources"],
                "axioms": r["axioms"], "graphs": {}, "exact_types": "PASS", "binders": "NOT_RUN",
                "closure": "NOT_RUN", "alternate": "NOT_RUN"}
    driver = load("compact_selected_index", VERIFY / "qualify_selected_index.py")
    paper = load("compact_selected_paper", VERIFY / "qualify_paper.py")
    folder = "preparation/selected-index"
    r = c.record(folder + "/selected-index.json")
    stock = c.record(folder + "/stock.json", r["stock_receipt_sha256"])
    alt = c.record(folder + "/alternate.json", r["alternate_receipt_sha256"])
    for record in (r, stock, alt):
        check_identity(record, c.ident)
    require(r["scope"] == "CONDITIONAL_SELECTED_INDEX_TERMINAL_ONLY" and r["supplier_proved"] is False and
            r["proof_authority"] is False and r["scientific_admission"] is False and stock["group"] == "selected-index" and
            alt["group"] == "selected-index" and alt["stock_sha256"] == digest(c.root / folder / "stock.json"),
            "selected-index conditional scope/admission drift")
    require(COMPILER in stock["compiler"], "selected-index compiler epoch differs")
    check_selected_interface(c, driver, source, r, stock)
    supply = driver.statement()
    fixture = c.source("verification/step4-pr333/expected/SelectedIndexSupplyExpected.lean")
    require(driver.EXPECTED_BLOB == r["expected_fixture_blob"], "selected-index fixture differs")
    module = driver.S34P + "Terminal"
    c.source(module_path(module, ".lean"))
    exact_population(stock["objects"], [module], "selected-index object modules")
    c.stage_object("candidate/" + module, stock["objects"][module], ".lake/build/lib/lean/" + module_path(module))
    log = c.file(folder + "/exact-types-and-axioms.log").read_text()
    require(log.count(MARKER) == 1, "missing selected-index exact type")
    check_axioms(log, [driver.ROOT], stock["axioms"])
    endpoints = [("selected_index_conditional", driver.ROOT, "(" + supply + ") → RiemannHypothesis", [])]
    wanted = "import Lean\nimport " + module + "\n" + paper.exact_type_probe(endpoints) + \
        "set_option pp.universes false\n#print axioms " + driver.ROOT + "\n"
    require(c.file(folder + "/PaperProofs.lean").read_text() == wanted,
            "selected-index actual expected-type probe differs")
    controls = c.file(folder + "/SelectedIndexControls.lean", r["control_source_sha256"])
    require(controls.read_text() == driver.controls(supply), "selected-index controls differ from frozen cap/witness contract")
    text = c.file(folder + "/selected-index-controls.log", r["control_log_sha256"]).read_text()
    actual = [line.partition(driver.MARKER)[2].strip() for line in text.splitlines() if driver.MARKER in line]
    exact_population(actual, list(driver.negative_types(supply)), "selected-index negative controls")
    require(text.count(driver.HYPOTHESIS) == 1, "missing actual selected-index hypothesis comparison")
    cuts = c.file(folder + "/dependency-cuts.log", stock["dependency_cut_sha256"]).read_text()
    paper.check_closure_markers(cuts, [driver.ROOT])
    require(alt["nanoda_accepted"] is True and alt["lean_kernel_accepted"] is True, "selected-index comparator did not finish")
    check_markers(c.file(folder + "/compare.log").read_text())
    exact_population(alt["exports"], ["PaperChallenge", "PaperSolution"], "selected-index reported exports")
    for name, export in alt["exports"].items():
        c.file(folder + "/" + name + ".lean", export["source_sha256"])
    return {"roots": [[driver.ROOT, module, "(" + supply + ") → RiemannHypothesis"]],
            "compiler": stock["compiler"], "mathlib": MATHLIB, "effective_source_inventory": source["sources"],
            "axioms": stock["axioms"], "graphs": {}, "exact_types": "PASS", "binders": "NOT_RUN",
            "closure": "DEPENDENCY_CUT_ONLY_FULL_GRAPH_NOT_RETAINED",
            "alternate": "REPORTED_ACCEPTANCE_EXPORT_PAYLOADS_NOT_RETAINED"}


def inspect(c):
    require(c.scope in SCOPES, "unsupported compact scope")
    if c.scope in ANALYTIC:
        result = analytic(c)
    elif c.scope == "generic":
        result = generic(c)
    elif c.scope in GEOMETRY:
        result = geometry(c)
    else:
        result = historical(c)
    return c.finish(result)


def compare_records(a, b):
    require(a["schema"] == b["schema"] == SCHEMA + "_CAPTURE", "unsupported capture receipt")
    require(a["head"] == b["head"] and a["tree"] == b["tree"] and a["scope"] == b["scope"], "repeat source/scope differs")
    require(a["normalized"] == b["normalized"], "fresh project root/fixture/object/closure results differ")
    require(different_hosts(a["execution"], b["execution"]) or
            a["execution"]["stage"] != b["execution"]["stage"], "same execution stage is not an independent project repeat")
    result = a["normalized"]
    missing = ["independently_authenticated_dependency_rebuilds"]
    for phase, accepted in (("binders", "PASS"), ("closure", "PASS_COMPLETE_FOUR_CHANNELS"),
                            ("alternate", "PASS_RETAINED_EXPORTS_AND_ACTUAL_KERNEL_LOGS")):
        if result[phase] != accepted:
            missing.append(phase)
    return {"schema": SCHEMA, "head": a["head"], "tree": a["tree"], "scope": a["scope"],
            "root_count": len(result["roots"]), "roots": result["roots"],
            "fresh_project_repeat": "PASS_ACTUAL_RETAINED_OBJECTS_AND_REPARSED_EVIDENCE",
            "exact_types": result["exact_types"], "binders": result["binders"], "closure": result["closure"],
            "alternate": result["alternate"], "independent_dependency_rebuild": "NOT_ESTABLISHED",
            "missing_full_qualification_gates": missing, "full_qualification": False,
            "proof_acceptance": False, "scientific_admission": False, "supplier_promotions": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    for mode in ("capture", "compare"):
        p = sub.add_parser(mode)
        p.add_argument("--repo", type=Path, default=REPO)
        p.add_argument("--scope", choices=sorted(SCOPES), required=True)
        if mode == "capture":
            p.add_argument("--root", type=Path, required=True)
            p.add_argument("--stage", type=Path, required=True)
            p.add_argument("--work", type=Path)
        else:
            p.add_argument("--first", type=Path, required=True)
            p.add_argument("--second", type=Path, required=True)
            p.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.mode == "capture":
        inspect(Context(args.repo, args.root, args.scope, stage=args.stage, work=args.work, capture=True))
        print("COMPACT_ACTUAL_OBJECT_CAPTURE_PASS", args.scope)
    else:
        require(args.first.resolve() != args.second.resolve(), "same artifact directory")
        require(not args.out.exists(), "repeat report must be new")
        a, b = [inspect(Context(args.repo, p, args.scope)) for p in (args.first, args.second)]
        result = compare_records(a, b)
        result["captures"] = [digest(p / "readback/manifest.json") for p in (args.first, args.second)]
        args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

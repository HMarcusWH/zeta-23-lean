"""DRAFT negative controls for exact stock, alternate and finite-study joins."""

import copy
from contextlib import redirect_stdout
from hashlib import sha256
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import aggregate_research as aggregate
import qualify_research as native
import replay_research as research

HEAD, TREE, MANIFEST = "a" * 40, "b" * 40, "c" * 64


def native_receipt(scope, catalog):
    rows = native.rows_for(catalog, scope)
    report = {"schema": native.SCHEMA + "_REPEAT", "scope": scope, "head": HEAD, "tree": TREE,
              "root_denominator": len(rows), "unit_denominator": 0, "roots": rows,
              "repeat": "PASS_INDEPENDENT_DEPENDENCY_REBUILD", "alternate": "PASS_BOTH",
              "runtime_authentication": "PASS_BOTH", "proof_acceptance": False,
              "supplier_promotions": 0, "input_receipts": ["1" * 64, "2" * 64],
              "qualification": "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION"}
    if scope in native.SCOPES:
        report.update(qualification="PASS_STOCK_TYPE_AXIOM_CLOSURE_RUNTIME_ONLY",
                      alternate="INCOMPLETE", alternate_campaign="REQUIRES_ALL_SEPARATE_PARTITIONS")
    return report


def finite_receipt(study, manifest=MANIFEST):
    engine = research.engine_for(study)
    return {"schema": research.SCHEMA, "head": HEAD, "tree": TREE, "study": study,
            "research_head": native.RESEARCH, "engine_commit": engine,
            "engine_tree": research.ENGINE_TREES.get(engine),
            "payload_manifest_sha256": manifest, "commands_sha256": "d" * 64,
            "finite_program_count": research.GROUPS[study.removeprefix("finite-")]
            if study.startswith("finite-") else None,
            "status": "PASS_FINITE_REPLAY_ONLY", "proof_acceptance": False,
            "canonical_admission": False, "independent_approval": False,
            "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
            "execution": {"repository": "/producer/repo", "output": "/producer/proof",
                          "engine": "/producer/engine" if engine else None,
                          "python": "/producer/python"}}


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def write_finite_bundle(directory, receipt):
    directory.mkdir(parents=True, exist_ok=True)
    execution = receipt["execution"]
    package = Path(execution["repository"]) / research.PAYLOAD
    engine = Path(execution["engine"]) if execution["engine"] else None
    cwd, command = research.command_for(receipt["study"], package, engine,
                                        Path(execution["output"]), execution["python"])
    inventory = [execution["python"], "-IB", "check.py", "--inventory-only"]
    records = []
    for label, working, argv in (("inventory-before", package, inventory),
                                 ("replay", cwd, command), ("inventory-after", package, inventory)):
        log = directory / (label + ".log")
        log.write_text("test execution " + label + "\n")
        records.append({"label": label, "command": argv, "cwd": str(working),
                        "started_utc": "2026-12-14T00:00:00+00:00", "exit_code": 0,
                        "log": log.name, "sha256": sha256(log.read_bytes()).hexdigest()})
    write_json(directory / "commands.json", records)
    receipt["commands_sha256"] = sha256((directory / "commands.json").read_bytes()).hexdigest()
    write_json(directory / "receipt.json", receipt)
    return records


class ResearchAggregateControls(unittest.TestCase):
    def setUp(self):
        self.catalog = native.load_catalog()

    def test_complete_stock_and_alternate_censuses_pass(self):
        for scope in native.EXECUTION_SCOPES:
            aggregate.validate_native(native_receipt(scope, self.catalog), scope, HEAD, TREE, self.catalog)
        self.assertEqual(len(native.SCOPES), 3)
        self.assertEqual(len(native.PARTITIONS), 10)

    def test_native_scope_source_schema_and_49_root_coverage_cannot_change(self):
        scope = native.PARTITIONS[0]
        report = native_receipt(scope, self.catalog)
        for key, value in (("schema", "unknown"), ("scope", native.PARTITIONS[1]),
                           ("head", "f" * 40), ("tree", "f" * 40), ("roots", report["roots"][:-1]),
                           ("root_denominator", 1), ("unit_denominator", 186)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                aggregate.validate_native({**report, key: value}, scope, HEAD, TREE, self.catalog)

    def test_incomplete_copied_or_promoted_native_receipt_rejects(self):
        scope = native.PARTITIONS[0]
        report = native_receipt(scope, self.catalog)
        for key, value in (("repeat", "PASS_FRESH_PROJECT_REPEAT_ONLY"),
                           ("alternate", "INCOMPLETE"), ("runtime_authentication", "INCOMPLETE"),
                           ("qualification", "PARTIAL_EVIDENCE_COMPARISON_ONLY"),
                           ("proof_acceptance", True), ("supplier_promotions", 1),
                           ("input_receipts", ["1" * 64, "1" * 64]),
                           ("input_receipts", ["1" * 64]), ("input_receipts", ["x" * 64, "2" * 64])):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                aggregate.validate_native({**report, key: value}, scope, HEAD, TREE, self.catalog)

    def test_stock_pair_cannot_substitute_for_an_alternate_partition(self):
        stock = native_receipt(native.SCOPES[0], self.catalog)
        for field in ("alternate_campaign", "qualification"):
            bad = {**stock, field: "PASS"}
            with self.assertRaises(ValueError):
                aggregate.validate_native(bad, native.SCOPES[0], HEAD, TREE, self.catalog)
        with self.assertRaises(ValueError):
            aggregate.validate_native(stock, native.PARTITIONS[0], HEAD, TREE, self.catalog)

    def test_all_nineteen_studies_use_exact_source_and_correct_engine_epoch(self):
        self.assertEqual(len(research.STUDIES), 19)
        self.assertEqual(sum(research.GROUPS.values()), 54)
        for study in research.STUDIES:
            aggregate.validate_finite(finite_receipt(study), study, HEAD, TREE, MANIFEST)
            self.assertEqual(research.engine_for(study), None if study.startswith("finite-") else
                             research.LATE_ENGINE if study in research.LATE_STUDIES else research.EARLY_ENGINE)

    def test_finite_source_engine_tree_population_and_open_holds_cannot_change(self):
        study = "enc-filter"
        report = finite_receipt(study)
        changes = {"schema": "unknown", "study": "enc-stencil", "head": "f" * 40,
                   "tree": "f" * 40, "research_head": "f" * 40,
                   "engine_commit": research.LATE_ENGINE, "engine_tree": "f" * 40,
                   "payload_manifest_sha256": "f" * 64, "finite_program_count": 54,
                   "status": "RUNNING", "commands_sha256": "not-a-hash",
                   "proof_acceptance": True, "canonical_admission": True,
                   "independent_approval": True, "RH": "PROVED", "C1": "PROVED", "Step4": "PROVED"}
        for key, value in changes.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                aggregate.validate_finite({**report, key: value}, study, HEAD, TREE, MANIFEST)

    def test_finite_engine_presence_and_absolute_execution_binding_are_required(self):
        for study, key, value in (("finite-advances", "engine", "/unexpected/engine"),
                                  ("enc-filter", "engine", None),
                                  ("enc-filter", "repository", "relative"),
                                  ("enc-filter", "python", "python3")):
            report = finite_receipt(study)
            report["execution"][key] = value
            with self.subTest(study=study, key=key), self.assertRaises(ValueError):
                aggregate.validate_finite(report, study, HEAD, TREE, MANIFEST)

    def test_original_full_and_rust_replays_are_required_commands(self):
        package, engine, output = Path("/package"), Path("/engine"), Path("/output")
        for study in research.STUDIES:
            cwd, command = research.command_for(study, package, engine, output, "/python")
            self.assertTrue(cwd == package or package in cwd.parents)
            self.assertNotIn("--quick", command)
            self.assertNotIn("--portable", command)
        self.assertEqual(research.command_for("signed-dual", package, engine, output)[1][-1], "--full")
        self.assertEqual(research.command_for("fixed-center-descent", package, engine, output)[1][-1], "--with-rust")
        with self.assertRaisesRegex(ValueError, "Unknown"):
            research.command_for("finite-unknown", package, engine, output)

    def test_actual_retained_finite_commands_and_logs_pass(self):
        with tempfile.TemporaryDirectory() as work:
            for study in research.STUDIES:
                directory, receipt = Path(work) / study, finite_receipt(study)
                write_finite_bundle(directory, receipt)
                aggregate.finite_bundle(directory, receipt)

    def test_changed_log_commands_census_exit_status_or_replay_mode_rejects(self):
        for mutation in ("log", "commands-hash", "missing-stage", "exit", "partial-mode",
                         "wrong-engine", "wrong-cwd", "missing-inventory", "path-traversal"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as work:
                directory, receipt = Path(work), finite_receipt("signed-dual")
                records = write_finite_bundle(directory, receipt)
                if mutation == "log":
                    (directory / "replay.log").write_text("changed")
                elif mutation == "commands-hash":
                    (directory / "commands.json").write_text("[]")
                else:
                    if mutation == "missing-stage":
                        records.pop()
                    elif mutation == "exit":
                        records[1]["exit_code"] = 1
                    elif mutation == "partial-mode":
                        records[1]["command"][-1] = "--quick"
                    elif mutation == "wrong-engine":
                        records[1]["command"][-2] = "/different/engine"
                    elif mutation == "wrong-cwd":
                        records[1]["cwd"] = "/different/research"
                    elif mutation == "missing-inventory":
                        records[0]["command"] = ["true"]
                    else:
                        records[1]["log"] = "../replay.log"
                    write_json(directory / "commands.json", records)
                    receipt["commands_sha256"] = sha256((directory / "commands.json").read_bytes()).hexdigest()
                with self.assertRaises(ValueError):
                    aggregate.finite_bundle(directory, receipt)

    def artifacts(self, directory):
        repo, root = directory / "repo", directory / "artifacts"
        payload = repo / research.PAYLOAD
        payload.mkdir(parents=True)
        (payload / "SHA256SUMS").write_text("frozen manifest\n")
        manifest = sha256((payload / "SHA256SUMS").read_bytes()).hexdigest()
        root.mkdir()
        for scope in native.EXECUTION_SCOPES:
            target = root / ("pr340-native-repeat-" + scope + "-123-2")
            target.mkdir()
            name = "native-stock-gate.json" if scope in native.SCOPES else "native-full-gate.json"
            write_json(target / name, native_receipt(scope, self.catalog))
        for study in research.STUDIES:
            write_finite_bundle(root / ("pr340-research-" + study + "-123-2"), finite_receipt(study, manifest))
        return repo, root

    def call_join(self, repo, root, output, **changes):
        args = {"repo": repo, "root": root, "output": output, "run": "123", "attempt": "2",
                "stock_jobs": "success", "alternate_jobs": "success", "research_jobs": "success", **changes}
        with patch.object(native, "git", side_effect=lambda r, *cmd: (TREE if cmd[-1].endswith("{tree}") else HEAD).encode()), \
                redirect_stdout(io.StringIO()):
            return aggregate.aggregate(**args)

    def test_complete_32_current_attempt_artifacts_join_both_formal_campaigns_and_nineteen_studies(self):
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            repo, root = self.artifacts(directory)
            result = self.call_join(repo, root, directory / "join.json")
            self.assertEqual(len(result["input_receipt_sha256"]), 32)
            self.assertEqual((result["stock_pairs"], result["alternate_partition_pairs"],
                              result["native_roots"], result["finite_studies"]), (3, 10, 49, 19))
            self.assertIs(result["proof_acceptance"], False)
            self.assertEqual((result["RH"], result["C1"], result["Step4"]), ("OPEN", "OPEN", "OPEN"))

    def test_missing_extra_or_prior_attempt_artifacts_reject(self):
        for change in ("missing", "extra", "prior-attempt"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as work:
                directory = Path(work)
                repo, root = self.artifacts(directory)
                if change == "extra":
                    (root / "unexpected").mkdir()
                else:
                    first = next(root.iterdir())
                    first.rename(directory / "omitted" if change == "missing" else
                                 root / (first.name.removesuffix("-2") + "-1"))
                with self.assertRaisesRegex(ValueError, "Missing or unexpected"):
                    self.call_join(repo, root, directory / "join.json")

    def test_failed_skipped_or_cancelled_job_cannot_be_covered_by_retained_artifacts(self):
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            repo, root = self.artifacts(directory)
            for key in ("stock_jobs", "alternate_jobs", "research_jobs"):
                for state in ("failure", "cancelled", "skipped"):
                    with self.subTest(key=key, state=state), self.assertRaisesRegex(ValueError, "did not succeed"):
                        self.call_join(repo, root, directory / "join.json", **{key: state})

    def test_native_comparison_extra_files_and_symlink_artifacts_reject(self):
        for mutation in ("extra", "symlink"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as work:
                directory = Path(work)
                repo, root = self.artifacts(directory)
                first = root / ("pr340-native-repeat-" + native.SCOPES[0] + "-123-2")
                if mutation == "extra":
                    (first / "unreviewed.json").write_text("{}")
                else:
                    held = directory / "held"
                    first.rename(held)
                    first.symlink_to(held, target_is_directory=True)
                with self.assertRaises(ValueError):
                    self.call_join(repo, root, directory / "join.json")


if __name__ == "__main__":
    unittest.main()

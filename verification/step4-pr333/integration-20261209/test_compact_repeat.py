"""Reject fabricated compact repeats and preserve incomplete-scope boundaries."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare_compact as gate


class CompactRepeatControls(unittest.TestCase):
    def test_both_log_derivatives_bound_on_capture_and_relocated_readback(self):
        overlay = gate.load("test_compact_analytic_overlay", HERE / "analytic/compatibility/apply.py")
        _, manifest = overlay.manifest_bytes()
        ident = {k: gate.git(gate.REPO, "rev-parse", rev).decode().strip()
                 for k, rev in (("head", "HEAD"), ("tree", "HEAD^{tree}"))}
        with tempfile.TemporaryDirectory() as work:
            root, stage = Path(work) / "receipts", Path(work) / "stage"
            before = root / "weighted-compatibility/source-before.json"
            before.parent.mkdir(parents=True)
            preparation = root / "preparation/s3-source.json"
            preparation.parent.mkdir()
            receipt = before.with_name("source-effective.json")
            sources = {}
            for path in overlay.EDITS:
                raw = (gate.REPO / path).read_bytes()
                sources[path] = gate.sha(raw)
                (stage / path).parent.mkdir(parents=True, exist_ok=True)
                (stage / path).write_bytes(overlay.transform(raw, manifest, path))
            original = json.dumps({**ident, "sources": sources}).encode()
            preparation.write_bytes(original)
            before.write_bytes(original)
            source = overlay.effective_receipt(original, "/other-host/source-before.json", manifest)
            receipt.write_text(json.dumps(source))
            c = gate.Context(gate.REPO, root, "s2", stage=stage, capture=True, ident=ident)
            self.assertEqual(gate.check_analytic_overlay(c, gate.digest(receipt)), source)
            c.finish({"scope": "s2"})
            readback = gate.Context(gate.REPO, root, "s2", ident=ident)
            self.assertEqual(gate.check_analytic_overlay(readback, gate.digest(receipt)), source)
            readback.finish({"scope": "s2"})
            (stage / overlay.GAMMA).write_bytes((gate.REPO / overlay.GAMMA).read_bytes())
            with self.assertRaisesRegex(ValueError, "live analytic source differs"):
                gate.check_analytic_overlay(c, gate.digest(receipt))
            for path in overlay.EDITS:
                bad = deepcopy(source)
                bad["sources"][path] = sources[path]
                receipt.write_text(json.dumps(bad))
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, "unreviewed"):
                    gate.check_analytic_overlay(readback, gate.digest(receipt))
            preparation.write_bytes(original + b"\n")
            with self.assertRaisesRegex(ValueError, "evidence digest drift"):
                gate.check_analytic_overlay(readback, gate.digest(receipt))

    def test_selected_interface_reconstructs_exact_change(self):
        driver = gate.load("selected_binding", gate.VERIFY / "qualify_selected_index.py")
        head = gate.git(gate.REPO, "rev-parse", "HEAD").decode().strip()
        binding = driver.interface_binding(head)
        prefix = gate.module_path(driver.PREFIX, ".lean")
        displacement = gate.module_path(driver.DISPLACEMENT, ".lean")
        self.assertEqual(set(binding["files"]), {prefix, displacement})
        self.assertEqual(binding["files"][prefix], {
            "original_sha256": "466bc7f7be6bcba8264b2de042a1ff1e5f0e008321931b04d94ce013b7d69ed1",
            "effective_sha256": "e557d1a339cf14efea876128dfa6e50439d3f9e7775cc31c8110d955a7e7b0c4"})
        self.assertEqual(binding["files"][displacement]["original_sha256"],
                         binding["files"][displacement]["effective_sha256"])
        original_git = driver.git
        for path in (prefix, displacement):
            def changed(*args):
                raw = original_git(*args)
                return raw + b"\n" if args[-1] == head + ":" + path else raw
            with self.subTest(path=path), patch.object(driver, "git", changed):
                with self.assertRaisesRegex(ValueError, "interface drift"):
                    driver.interface_binding(head)

    def test_selected_interface_readback_rejects_forged_history(self):
        driver = gate.load("selected_readback", gate.VERIFY / "qualify_selected_index.py")
        head = gate.git(gate.REPO, "rev-parse", "HEAD").decode().strip()
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        c = gate.Context(gate.REPO, Path(work.name), "selected-index", stage=Path(work.name),
                         capture=True, ident={"head": head})
        binding = driver.interface_binding(head)
        stock = {"baseline": driver.CARRIER_REVISION}
        receipt = {"interface_source_baseline": driver.BASE, "interface_binding": binding}
        source = {"sources": {p: row["effective_sha256"] for p, row in binding["files"].items()}}
        gate.check_selected_interface(c, driver, source, receipt, stock)
        prefix = gate.module_path(driver.PREFIX, ".lean")
        for target, key, value in ((stock, "baseline", driver.BASE),
                                   (receipt, "interface_source_baseline", driver.CARRIER_REVISION),
                                   (binding["files"][prefix], "original_sha256", "0" * 64),
                                   (source["sources"], prefix, "0" * 64)):
            with self.subTest(key=key), patch.dict(target, {key: value}):
                with self.assertRaisesRegex(ValueError, "interface"):
                    gate.check_selected_interface(c, driver, source, receipt, stock)

    def record(self, stage="/private/a", *, closure="PASS_COMPLETE_FOUR_CHANNELS", alternate=None):
        normalized = {"head": "a" * 40, "tree": "b" * 40, "scope": "s34", "roots": [["Actual.root", "Actual", "Expected"]],
                      "object_hashes": {"candidate/Actual": "c" * 64}, "exact_types": "PASS", "binders": "PASS",
                      "closure": closure, "alternate": alternate or "PASS_RETAINED_EXPORTS_AND_ACTUAL_KERNEL_LOGS",
                      "proof_acceptance": False}
        return {"schema": gate.SCHEMA + "_CAPTURE", "head": "a" * 40, "tree": "b" * 40, "scope": "s34",
                "normalized": normalized, "execution": {
                    "host_schema": "PR333_EXECUTION_HOST_V1", "hostname": "host", "stage": stage,
                    "kernel_boot_id": "11111111-1111-4111-8111-111111111111"}}

    def test_complete_project_repeat_still_not_full_dependency_qualification(self):
        result = gate.compare_records(self.record(), self.record("/private/b"))
        self.assertEqual(result["fresh_project_repeat"], "PASS_ACTUAL_RETAINED_OBJECTS_AND_REPARSED_EVIDENCE")
        self.assertFalse(result["full_qualification"])
        self.assertFalse(result["proof_acceptance"])
        self.assertEqual(result["missing_full_qualification_gates"], ["independently_authenticated_dependency_rebuilds"])

    def test_s3_partial_result_cannot_be_promoted_by_repeat(self):
        a = self.record(closure="NOT_RUN", alternate="NOT_RUN")
        a["normalized"]["binders"] = "NOT_RUN"
        b = deepcopy(a); b["execution"]["stage"] = "/private/b"
        result = gate.compare_records(a, b)
        self.assertEqual(result["missing_full_qualification_gates"],
                         ["independently_authenticated_dependency_rebuilds", "binders", "closure", "alternate"])
        self.assertFalse(result["full_qualification"])

    def test_selected_index_cut_and_deleted_exports_remain_incomplete(self):
        a = self.record(closure="DEPENDENCY_CUT_ONLY_FULL_GRAPH_NOT_RETAINED",
                        alternate="REPORTED_ACCEPTANCE_EXPORT_PAYLOADS_NOT_RETAINED")
        b = deepcopy(a); b["execution"]["stage"] = "/private/b"
        result = gate.compare_records(a, b)
        self.assertIn("closure", result["missing_full_qualification_gates"])
        self.assertIn("alternate", result["missing_full_qualification_gates"])

    def test_original_fixtures_bind_the_replayed_provenance(self):
        driver = gate.load("test_provenance", gate.VERIFY / "r3-integration-20261210/gwin_original.py")
        scopes = json.loads((HERE / "analytic/scopes.json").read_bytes())["scopes"]
        for scope, count in (("s1-original", 1), ("s2-original", 1), ("gwin-original", 4)):
            with self.subTest(scope=scope), tempfile.TemporaryDirectory() as work:
                root = Path(work)
                prefix = "gamma" if scope == "gwin-original" else "weighted"
                receipt = root / f"proof/{prefix}-original-successor-provenance.json"
                driver.main(["authenticate", "--scope", scope, "--out", str(receipt)])
                record = json.loads(receipt.read_bytes())
                ident = {k: record[k] for k in ("head", "tree")}
                c = gate.Context(gate.REPO, root, scope, stage=root, capture=True, ident=ident)
                revisions = gate.adopted_fixture_revisions(c, scopes[scope])
                self.assertEqual(len(revisions), count)
                for row in scopes[scope]["fixtures"]:
                    c.source(row["path"], row["sha256"], revisions.get(row["path"], row["freeze"]))
                if scope == "gwin-original":
                    record["provenance"]["successor_provenance"][0]["repairs"].pop()
                    receipt.write_text(json.dumps(record))
                    with self.assertRaisesRegex(ValueError, "provenance differs"):
                        gate.adopted_fixture_revisions(c, scopes[scope])

    def test_source_tree_or_head_drift_rejected(self):
        for key in ("head", "tree", "scope"):
            a, b = self.record(), self.record("/private/b")
            b[key] = "different"
            with self.assertRaisesRegex(ValueError, "source/scope"):
                gate.compare_records(a, b)

    def test_missing_root_or_changed_object_rejected(self):
        for key, value in (("roots", []), ("object_hashes", {"candidate/Actual": "d" * 64}),
                           ("closure", "NOT_RUN")):
            a, b = self.record(), self.record("/private/b")
            b["normalized"][key] = value
            with self.assertRaisesRegex(ValueError, "root/fixture/object/closure"):
                gate.compare_records(a, b)

    def test_same_execution_not_a_repeat(self):
        with self.assertRaisesRegex(ValueError, "same execution"):
            gate.compare_records(self.record(), self.record())

    def test_equal_logical_paths_on_distinct_kernel_boots_are_independent(self):
        a, b = self.record(), self.record()
        b["execution"]["kernel_boot_id"] = "22222222-2222-4222-8222-222222222222"
        result = gate.compare_records(a, b)
        self.assertEqual(result["fresh_project_repeat"], "PASS_ACTUAL_RETAINED_OBJECTS_AND_REPARSED_EVIDENCE")
        self.assertFalse(result["full_qualification"])

    def test_different_job_labels_do_not_create_independence(self):
        a, b = self.record(), self.record()
        a["execution"]["run_id"], b["execution"]["run_id"] = "1", "2"
        a["execution"]["repeat"], b["execution"]["repeat"] = "a", "b"
        with self.assertRaisesRegex(ValueError, "same execution"):
            gate.compare_records(a, b)

    def test_old_capture_cannot_be_relabelled_as_new_execution_evidence(self):
        a, b = self.record(), self.record("/private/b")
        b["schema"] = "PR333_COMPACT_PROJECT_REPEAT_V1_CAPTURE"
        with self.assertRaisesRegex(ValueError, "unsupported"):
            gate.compare_records(a, b)
        b["schema"] = a["schema"]
        del b["execution"]["kernel_boot_id"]
        with self.assertRaisesRegex(ValueError, "kernel boot ID"):
            gate.compare_records(a, b)

    def test_unknown_schema_rejected(self):
        a, b = self.record(), self.record("/private/b")
        b["schema"] = "FUTURE_GREEN_WRAPPER"
        with self.assertRaisesRegex(ValueError, "unsupported"):
            gate.compare_records(a, b)

    def test_named_root_population_rejects_missing_duplicate_wrong(self):
        gate.exact_population(["a", "b"], ["a", "b"], "roots")
        for rows in (["a"], ["a", "a"], ["a", "c"]):
            with self.assertRaises(ValueError):
                gate.exact_population(rows, ["a", "b"], "roots")

    def test_module_inventory_counts_mapping_keys_not_metadata_as_counts(self):
        objects = {"A": {"sha256": "a" * 64, "archive": "A.olean"},
                   "B": {"sha256": "b" * 64, "archive": "B.olean"}}
        gate.exact_population(objects, ["A", "B"], "analytic object modules")
        gate.exact_population({k: v["sha256"] for k, v in objects.items()}, ["A", "B"],
                              "selected-index object modules")
        for bad in ({"A": objects["A"]}, {**objects, "C": objects["A"]},
                    {"A": objects["A"], "C": objects["B"]}):
            with self.assertRaisesRegex(ValueError, "object modules"):
                gate.exact_population(bad, ["A", "B"], "analytic object modules")

    def test_fabricated_pass_without_actual_axiom_reports_rejected(self):
        with self.assertRaisesRegex(ValueError, "axiom roots"):
            gate.check_axioms("PASS\nSTOCK_EXACT_CLOSURE_PASS\n", ["Actual.root"], {"Actual.root": []})
        with self.assertRaises(ValueError):
            gate.check_axioms("'Actual.root' depends on axioms: [sorryAx]\n", ["Actual.root"], {"Actual.root": []})

    def test_axiom_population_rejects_duplicates_and_wrong_receipt(self):
        good = "'Actual.root' does not depend on any axioms\n"
        gate.check_axioms(good, ["Actual.root"], {"Actual.root": []})
        with self.assertRaises(ValueError):
            gate.check_axioms(good * 2, ["Actual.root"], {"Actual.root": []})
        with self.assertRaisesRegex(ValueError, "receipt differs"):
            gate.check_axioms(good, ["Actual.root"], {"Actual.root": ["propext"]})

    def test_unsafe_paths_rejected(self):
        for name in ("../secret", "/absolute", "", ".", "logs/../../outside", "C:outside",
                     r"C:\outside", r"logs\..\outside", r"\outside"):
            with self.assertRaises(ValueError):
                gate.safe_relative(name)

    def test_capture_binds_real_objects_and_rejects_artifact_tampering(self):
        ident = {"head": "a" * 40, "tree": "b" * 40}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp); stage = root / "stage"; stage.mkdir()
            (root / "proof").mkdir()
            (root / "proof/check.log").write_text("actual recorded check\n")
            obj = stage / "Actual.olean"; obj.write_bytes(b"recorded object bytes")
            expected = gate.digest(obj)
            c = gate.Context(root, root, "s34", stage=stage, capture=True, ident=ident)
            c.file("proof/check.log")
            c.object("candidate/Actual", expected, obj)
            normalized = {"roots": [["Actual.root", "Actual", "Expected"]], "exact_types": "PASS", "binders": "PASS",
                          "closure": "NOT_RUN", "alternate": "NOT_RUN"}
            c.finish(deepcopy(normalized))
            read = gate.Context(root, root, "s34", ident=ident)
            read.file("proof/check.log")
            read.object("candidate/Actual", expected)
            read.finish(deepcopy(normalized))
            (root / "readback/objects" / expected).write_bytes(b"changed object")
            bad = gate.Context(root, root, "s34", ident=ident)
            with self.assertRaisesRegex(ValueError, "digest drift"):
                bad.object("candidate/Actual", expected)

    def test_missing_actual_object_cannot_be_captured_from_hash_alone(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp); stage = root / "stage"; stage.mkdir()
            c = gate.Context(root, root, "s34", stage=stage, capture=True,
                             ident={"head": "a" * 40, "tree": "b" * 40})
            with self.assertRaisesRegex(ValueError, "actual recorded object absent"):
                c.object("candidate/Actual", "c" * 64, stage / "Missing.olean")

    def test_fabricated_capture_status_without_required_manifest_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "proof").mkdir()
            (root / "proof/receipt.json").write_text('{"status":"PASS"}')
            with self.assertRaises(FileNotFoundError):
                gate.Context(root, root, "s34", ident={"head": "a" * 40, "tree": "b" * 40})

    def test_scope_inventory_is_explicit_and_complete(self):
        self.assertEqual(len(gate.SCOPES), 18)
        self.assertIn("scalar", gate.GEOMETRY)
        self.assertNotIn("arbitrary-future-supplier", gate.SCOPES)


if __name__ == "__main__":
    unittest.main()

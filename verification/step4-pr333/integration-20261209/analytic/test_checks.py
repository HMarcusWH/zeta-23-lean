"""Controls for incomplete, stale and adversarial analytic evidence."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import checks

ROOT = "Zeta23.Step4Compression.Test.root"
MODULE = "Zeta23.Step4Compression.Test"
ROOTS = [(ROOT, MODULE)]


def stock_log(root=ROOT):
    return (f"info: {checks.TYPE_MARKER} {root}\ninfo: {checks.BINDER_MARKER} {root}\n"
            + f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]\n")


def node(name, module, kind="THEOREM", refs=()):
    return {"name": name, "module": module, "kind": kind,
            "type_refs": sorted(refs), "value_refs": [], "structural_refs": [], "instance_refs": []}


def graph_rows():
    return [node(ROOT, MODULE, refs=["propext"]), node("propext", "Init.Core", "AXIOM"),
            {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": 2, "roots": [list(x) for x in ROOTS]}]


class EvidenceControls(unittest.TestCase):
    def audit(self, rows, roots=ROOTS):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "graph.jsonl"
            path.write_text("".join(json.dumps(row) + "\n" for row in rows))
            return checks.audit_graph(path, roots)

    def test_exact_named_reports(self):
        self.assertEqual(checks.check_stock_log(stock_log(), [ROOT])[ROOT],
                         ["Classical.choice", "Quot.sound", "propext"])

    def test_missing_repeated_wrong_reports(self):
        good = stock_log()
        for bad in (good.replace(checks.TYPE_MARKER, "wrong"), good + good,
                    good.replace(ROOT, ROOT + "Other", 1), good + f"{checks.BINDER_MARKER} Unexpected.root\n"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                checks.check_stock_log(bad, [ROOT])

    def test_unknown_axiom_and_duplicate_axiom(self):
        for bad in (stock_log().replace("propext", "sorryAx"),
                    stock_log().replace("propext", "propext, propext")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                checks.check_stock_log(bad, [ROOT])

    def test_unrequested_axiom_report(self):
        with self.assertRaises(ValueError):
            checks.check_stock_log(stock_log() + "'Extra.root' does not depend on any axioms\n", [ROOT])

    def test_intended_negative_only(self):
        checks.check_negative(1, checks.TYPE_FAILURE)
        checks.check_negative(1, checks.TYPE_MARKER + " Test.root\n" + checks.BINDER_FAILURE,
                              checks.BINDER_FAILURE)
        for rc, text in ((0, checks.TYPE_FAILURE), (1, "missing import"),
                         (1, "object file does not exist\n" + checks.TYPE_FAILURE),
                         (1, checks.TYPE_FAILURE + "\n" + checks.TYPE_MARKER)):
            with self.subTest(rc=rc, text=text), self.assertRaises(ValueError):
                checks.check_negative(rc, text)

    def test_binder_control_must_reach_strict_check(self):
        with self.assertRaises(ValueError):
            checks.check_negative(1, checks.BINDER_FAILURE, checks.BINDER_FAILURE)

    def test_valid_four_channel_graph(self):
        result = self.audit(graph_rows())
        self.assertEqual(result["declarations"], 2)
        self.assertEqual(result["roots"], {ROOT: 2})

    def test_open_edges(self):
        rows = graph_rows()
        rows[0]["value_refs"] = ["not.in.graph"]
        with self.assertRaises(ValueError):
            self.audit(rows)

    def test_duplicate_or_unreachable_rows(self):
        for extra in (copy.deepcopy(graph_rows()[0]), node("unused.root", MODULE)):
            rows = graph_rows()
            rows.insert(2, extra)
            rows[-1]["count"] = 3
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.audit(rows)

    def test_four_channels_and_instance_inclusion(self):
        rows = graph_rows()
        del rows[0]["structural_refs"]
        with self.assertRaises(ValueError):
            self.audit(rows)
        rows = graph_rows()
        rows[0]["instance_refs"] = ["not.in.expression"]
        with self.assertRaises(ValueError):
            self.audit(rows)

    def test_forbidden_dependency_and_axiom(self):
        for name, kind in (("Data.exists_indexDvd_Bmu_divisible", "THEOREM"),
                           ("IsPolar.exists_window_sub_mul_le", "THEOREM"), ("evilAxiom", "AXIOM")):
            rows = graph_rows()
            rows[0]["type_refs"] = [name]
            rows[1] = node(name, "Zeta23Arithmetic.Test", kind)
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.audit(rows)

    def test_gwin_window_requires_real_signed_moment_inputs(self):
        root = checks.GWIN + "exists_window_sub_mul_le_gamma"
        module = "Zeta23.Step4Compression.Analytic.GWIN.GammaWindow"
        roots = [(root, module)]
        dependencies = sorted(checks.REQUIRED_DEPENDENCIES[root])
        rows = [node(root, module, refs=dependencies)]
        rows.extend(node(dep, "Zeta23.Step4Compression.Analytic.GWIN.GammaMoments") for dep in dependencies)
        rows.append({"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(rows),
                     "roots": [list(x) for x in roots]})
        self.assertEqual(self.audit(rows, roots)["roots"][root], 4)
        # A closed graph can still omit a required proof input; that must fail.
        for missing in dependencies:
            mutated = copy.deepcopy(rows)
            mutated[0]["type_refs"].remove(missing)
            mutated = [row for row in mutated if row.get("name") != missing]
            mutated[-1]["count"] -= 1
            with self.subTest(missing=missing), self.assertRaises(ValueError):
                self.audit(mutated, roots)

    def test_gwin_old_window_is_forbidden_transitively(self):
        root = checks.GWIN + "gamma_signed_mean_uniform"
        module = "Zeta23.Step4Compression.Analytic.GWIN.GammaWindow"
        roots = [(root, module)]
        old = "IsPolar.exists_window_sub_mul_le"
        rows = [node(root, module, refs=["indirect.wrapper"]),
                node("indirect.wrapper", module, refs=[old]), node(old, "Zeta23.ThmE.Final"),
                {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": 3, "roots": [list(x) for x in roots]}]
        with self.assertRaisesRegex(ValueError, "forbidden dependency"):
            self.audit(rows, roots)

    def test_inherited_search_path_is_rejected(self):
        import qualify
        from unittest.mock import patch
        with patch.dict("os.environ", {"LEAN_PATH": "/tmp/unreviewed-project-objects"}):
            with self.assertRaisesRegex(ValueError, "inherited LEAN_PATH"):
                qualify.clean_environment()
        with patch.dict("os.environ", {"LEAN_PATH": ""}):
            qualify.clean_environment()

    def test_source_receipt_binds_both_head_and_tree(self):
        import qualify
        expected = {"head": "current-head", "tree": "current-tree"}
        qualify.source_identity(dict(expected, sources={}), expected)
        for key in expected:
            changed = dict(expected)
            changed[key] = "old-source"
            with self.subTest(field=key), self.assertRaises(ValueError):
                qualify.source_identity(changed, expected)

    def test_origin_and_root_mismatch(self):
        for origin in ("Unknown.Root", "Zeta23.RHReference.Circular", "OAI.Unreviewed", MODULE + "Other"):
            rows = graph_rows()
            rows[0]["module"] = origin
            with self.subTest(origin=origin), self.assertRaises(ValueError):
                self.audit(rows)

    def test_footer_is_exact_and_final(self):
        for rows in (graph_rows()[:-1], graph_rows() + [node("after.footer", MODULE)]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.audit(rows)
        rows = graph_rows()
        rows[-1]["roots"][0][0] += "Changed"
        with self.assertRaises(ValueError):
            self.audit(rows)

    def test_scope_counts_and_fixture_bytes(self):
        import hashlib
        record = json.loads((Path(__file__).parent / "scopes.json").read_text())
        self.assertEqual({k: len(v["roots"]) for k, v in record["scopes"].items()},
                         {"s1": 25, "s2": 10, "gwin": 4, "family003-receiver": 1, "family003": 6,
                          "s1-original": 8, "s2-original": 2, "gwin-original": 7})
        for scope in record["scopes"].values():
            self.assertEqual(len(scope["roots"]), len({r["root"] for r in scope["roots"]}))
            for fixture in scope["fixtures"]:
                self.assertEqual(hashlib.sha256((checks.VERIFY.parents[1] / fixture["path"]).read_bytes()).hexdigest(),
                                 fixture["sha256"])
        self.assertEqual(record["original_contract_units"], 186)
        self.assertEqual(record["supplier_promotions"], 0)


class OriginalFixtureControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(checks.VERIFY / "r3-integration-20261210"))
        import gwin_original as driver
        cls.driver = driver
        cls.central = driver.load("weighted_control", driver.ANALYTIC)
        validator = driver.load("weighted_validator", driver.VALIDATOR)
        cls.proof = driver.checked_provenance(cls.central, validator)

    def test_weighted_scopes_preserve_registry_and_freezes(self):
        original = copy.deepcopy(self.central.SCOPES)
        for name, count in (("s1-original", 8), ("s2-original", 2)):
            scope = self.driver.weighted_scope(self.central, self.proof, name)
            self.assertEqual(scope, original["scopes"][name])
            self.assertEqual(len(scope["roots"]), count)
        self.assertEqual(self.central.SCOPES, original)

    def test_rejects_wrong_scope_or_unreviewed_weighted_transition(self):
        for name in ("gwin-original", "s1"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "unexpected weighted scope"):
                self.driver.weighted_scope(self.central, self.proof, name)
        for key in ("freeze", "sha256"):
            proof = copy.deepcopy(self.proof)
            proof["scope_snapshot"]["fixtures"][0][key] = "unreviewed"
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "weighted fixture"):
                self.driver.weighted_scope(self.central, proof, "s1-original")
        proof = copy.deepcopy(self.proof)
        proof["successor_provenance"][0]["repairs"].pop()
        with self.assertRaisesRegex(ValueError, "fixture freeze differs"):
            self.driver.weighted_scope(self.central, proof, "s2-original")


class CompatibilityControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import importlib.util
        import subprocess
        spec = importlib.util.spec_from_file_location("analytic_overlay_control", Path(__file__).parent / "compatibility/apply.py")
        cls.overlay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.overlay)
        cls.manifest_bytes, cls.manifest = cls.overlay.manifest_bytes()
        cls.original = subprocess.check_output(["git", "-C", cls.overlay.REPO, "show", "HEAD:" + cls.overlay.PATH])

    def test_exact_preimage_postimage_and_headers(self):
        import re
        modified = self.overlay.transform(self.original, self.manifest)
        self.assertEqual(self.overlay.blob(modified), self.overlay.AFTER)
        pattern = r"^(?:(?:private|protected)\s+)?(?:lemma|theorem)\s+.*?(?=\s*:=)"
        before = re.findall(pattern, self.original.decode(), re.M | re.S)
        after = re.findall(pattern, modified.decode(), re.M | re.S)
        self.assertEqual(len(before), 18)
        self.assertEqual(before, after)

    def test_overlay_rejects_wrong_preimage_or_repeat(self):
        changed = self.overlay.transform(self.original, self.manifest)
        for data in (self.original + b"\n", changed):
            with self.subTest(data=data[:30]), self.assertRaises(ValueError):
                self.overlay.transform(data, self.manifest)

    def test_overlay_rejects_widened_manifest(self):
        for field, value in (("path", "Other.lean"), ("after_git_blob", "0" * 40)):
            record = copy.deepcopy(self.manifest)
            record["rows"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.overlay.transform(self.original, record)

    def test_effective_receipt_requires_exact_predecessor_delta(self):
        with tempfile.TemporaryDirectory() as temp:
            old = {"head": "testhead", "sources": {self.overlay.PATH: self.manifest["rows"][0]["before_sha256"],
                                                  "Untouched.lean": "same"}}
            path = Path(temp) / "old.json"
            data = json.dumps(old).encode()
            path.write_bytes(data)
            effective = copy.deepcopy(old)
            effective["sources"][self.overlay.PATH] = self.manifest["rows"][0]["after_sha256"]
            effective["integration_compatibility"] = {
                "schema": "STEP4_ANALYTIC_STAGE_COMPATIBILITY_LINK_V1",
                "manifest_sha256": self.overlay.digest(self.manifest_bytes),
                "predecessor_receipt": str(path), "predecessor_receipt_sha256": self.overlay.digest(data),
                "path": self.overlay.PATH, "before_git_blob": self.overlay.BEFORE,
                "after_git_blob": self.overlay.AFTER, "proof_acceptance": False}
            self.overlay.validate_link(effective)
            bad = copy.deepcopy(effective)
            bad["sources"]["Untouched.lean"] = "silently changed"
            with self.assertRaises(ValueError):
                self.overlay.validate_link(bad)
            bad = copy.deepcopy(effective)
            bad["head"] = "different head"
            with self.assertRaises(ValueError):
                self.overlay.validate_link(bad)


class RellichCompatibilityControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import importlib.util
        spec = importlib.util.spec_from_file_location("rellich_overlay_control", Path(__file__).parent / "compatibility/rellich.py")
        cls.port = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.port)
        cls.manifest_data, cls.manifest = cls.port.manifest()

    def test_rellich_known_tree_and_exact_delta(self):
        import re
        self.assertEqual(self.manifest["original_patched_tree"], self.port.BEFORE_TREE)
        self.assertEqual(self.manifest["effective_tree"], self.port.AFTER_TREE)
        self.assertEqual(len(self.manifest["rows"]), 2)
        self.assertEqual(self.manifest["rows"][0]["replacement"]["count"], 3)
        self.assertEqual(self.manifest["rows"][0]["public_declaration_headers_unchanged"], 5)
        original = (Path(__file__).parent / "compatibility/evidence/rellich-restrict-preimage.lean.txt").read_bytes()
        changed = self.port.transform(original, self.manifest)
        pattern = r"^(?:(?:private|noncomputable)\s+)*(?:def|lemma|theorem)\s+.*?(?=\s*(?::=|where\b))"
        before = re.findall(pattern, original.decode(), re.M | re.S)
        self.assertEqual(len(before), 6)
        self.assertEqual(before, re.findall(pattern, changed.decode(), re.M | re.S))
        with self.assertRaisesRegex(ValueError, "wrong Rellich source preimage"):
            self.port.transform(b"unreviewed upstream source", self.manifest)
        with self.assertRaisesRegex(ValueError, "wrong Rellich source preimage"):
            self.port.transform(changed, self.manifest)

    def test_smoothing_change_stays_separate_from_historical_compilation(self):
        row = self.manifest["rows"][1]
        self.assertEqual(row["module"], self.port.SMOOTHING)
        self.assertEqual(row["replacement"], {
            "before": "(s := K) (f := fun x : E => u x) hKm).2 hu",
            "after": "(s := K) (f := fun x : E => u x) hKm.nullMeasurableSet).2 hu", "count": 2})
        self.assertEqual(self.manifest["restrict_only_tree"], "a780227cda98b7cd9fd3cde2ae50677014700aab")
        self.assertNotEqual(self.port.RESTRICT_TREE, self.port.AFTER_TREE)
        self.assertEqual(self.manifest["status"], "SOURCE_COMPATIBILITY_ONLY_FULL_REPLAY_PENDING")
        with self.assertRaisesRegex(ValueError, "wrong Rellich source preimage"):
            self.port.transform(b"unreviewed smoothing source", self.manifest, 1)

    def test_rellich_inventory_rejects_missing_replaced_and_repeated_sources(self):
        rows = self.manifest["rows"]
        original = {row["module"]: row["before_sha256"] for row in rows}
        original["unrelated"] = "a" * 64
        dependency = {"revision": self.port.REVISION, "patched_tree": self.port.BEFORE_TREE,
                      "patch_sha256": self.manifest["original_patch_sha256"]}
        record = {"dependencies": {"rellich-kondrachov": dependency}, "source_sha256": dict(original)}
        result = self.port.effective_inventory(record, self.manifest)
        self.assertEqual(record["source_sha256"], original)
        self.assertEqual(result, {**original, **{row["module"]: row["after_sha256"] for row in rows}})
        for row in rows:
            for mutation in [None, "b" * 64, row["after_sha256"]]:
                source = dict(original)
                if mutation is None:
                    del source[row["module"]]
                else:
                    source[row["module"]] = mutation
                with self.assertRaisesRegex(ValueError, "preimage missing"):
                    self.port.effective_inventory({**record, "source_sha256": source}, self.manifest)

    def test_rellich_configuration_changes_only_effective_library(self):
        with tempfile.TemporaryDirectory() as temp:
            stage = Path(temp)
            config = stage / "family003.toml"
            content = 'name = "test"\n[[lean_lib]]\nname = "RellichKondrachov"\nsrcDir = ".family003/rellich-kondrachov"\n'
            config.write_text(content)
            actual = self.port.effective_configuration(config, stage, stage / ".family003/rellich-lean435")
            self.assertEqual(actual.decode(), content.replace('rellich-kondrachov"', 'rellich-lean435"'))
            config.write_text(content + content)
            with self.assertRaises(ValueError):
                self.port.effective_configuration(config, stage, stage / ".family003/rellich-lean435")

    def test_rellich_compiler_evidence_keeps_acceptance_separate(self):
        import gzip
        import hashlib
        evidence = Path(__file__).parent / "compatibility/evidence"
        record = json.loads((evidence / "rellich-repaired-compiler.json").read_text())
        self.assertEqual(record["exit"], 0)
        self.assertEqual(record["source_git_blob"], self.port.AFTER_BLOB)
        self.assertEqual(record["source_sha256"], self.manifest["rows"][0]["after_sha256"])
        self.assertFalse(record["proof_acceptance"])
        self.assertEqual(record["target_family003_root_checks"], 0)
        compressed = (evidence / "rellich-repaired.olean.gz").read_bytes()
        self.assertEqual(hashlib.sha256(compressed).hexdigest(), record["object_archive_sha256"])
        self.assertEqual(hashlib.sha256(gzip.decompress(compressed)).hexdigest(), record["object_sha256"])
        self.assertEqual(checks.sha256(evidence / "rellich-repaired-compile.log"), record["log_sha256"])
        original = gzip.decompress((evidence / "rellich-original-nonvanishing.log.gz").read_bytes())
        self.assertEqual(hashlib.sha256(original).hexdigest(), self.manifest["historical_evidence"]["log_sha256"])
        self.assertEqual(original.count(b"error: .family003/rellich-kondrachov/"), 33)


if __name__ == "__main__":
    unittest.main()

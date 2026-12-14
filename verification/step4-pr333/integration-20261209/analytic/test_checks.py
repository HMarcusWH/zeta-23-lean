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
        cls.original = {path: subprocess.check_output(["git", "-C", cls.overlay.REPO, "show", "HEAD:" + path])
                        for path in cls.overlay.EDITS}

    def test_exact_preimage_postimage_and_headers(self):
        import re
        pattern = r"^(?:(?:private|protected)\s+)?(?:lemma|theorem)\s+.*?(?=\s*:=)"
        for path, count in ((self.overlay.PATH, 18), (self.overlay.GAMMA, 7)):
            with self.subTest(path=path):
                modified = self.overlay.transform(self.original[path], self.manifest, path)
                self.assertEqual(self.overlay.blob(modified), self.overlay.EDITS[path][1])
                before = re.findall(pattern, self.original[path].decode(), re.M | re.S)
                after = re.findall(pattern, modified.decode(), re.M | re.S)
                self.assertEqual(len(before), count)
                self.assertEqual(before, after)

    def test_overlay_rejects_wrong_preimage_or_repeat(self):
        for path, original in self.original.items():
            changed = self.overlay.transform(original, self.manifest, path)
            for data in (original + b"\n", changed):
                with self.subTest(path=path), self.assertRaises(ValueError):
                    self.overlay.transform(data, self.manifest, path)

    def test_overlay_rejects_widened_manifest(self):
        for index, path in enumerate(self.original):
            for field, value in (("path", "Other.lean"), ("after_git_blob", "0" * 40),
                                 ("replacements", []), ("after_sha256", "f" * 64)):
                record = copy.deepcopy(self.manifest)
                record["rows"][index][field] = value
                with self.subTest(path=path, field=field), self.assertRaises(ValueError):
                    self.overlay.transform(self.original[path], record, path)
        for field, value in (("compiler", "wrong"), ("mathlib_commit", "0" * 40),
                             ("proof_acceptance", True), ("rows", self.manifest["rows"][:1])):
            record = copy.deepcopy(self.manifest)
            record[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.overlay.transform(self.original[self.overlay.PATH], record)

    def test_effective_receipt_requires_exact_predecessor_delta(self):
        with tempfile.TemporaryDirectory() as temp:
            old = {"head": "testhead", "sources": {p: self.overlay.digest(v) for p, v in self.original.items()}}
            old["sources"]["Untouched.lean"] = "same"
            path = Path(temp) / "old.json"
            data = json.dumps(old).encode()
            path.write_bytes(data)
            effective = self.overlay.effective_receipt(data, path, self.manifest)
            self.overlay.validate_link(effective)
            self.assertEqual({p for p in old["sources"] if old["sources"][p] != effective["sources"][p]},
                             {self.overlay.PATH, self.overlay.GAMMA})
            for item in ("manifest_sha256", "changes", "proof_acceptance"):
                bad = copy.deepcopy(effective)
                bad["integration_compatibility"][item] = True
                with self.subTest(field=item), self.assertRaises(ValueError):
                    self.overlay.validate_link(bad)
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

    def test_family003_inventory_reconstructed_from_original_review(self):
        port = self.port
        row = port.frequency_manifest()
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = row["original_config_sha256"]
        before = copy.deepcopy(upstream)
        receipt = port.external_receipt_v9(upstream, {"head": "test", "tree": "fixture"})
        self.assertEqual(upstream, before)
        self.assertFalse(receipt["proof_acceptance"])
        self.assertFalse(receipt["canonical_admission"])
        self.assertEqual(receipt["source_change_count"], 10)
        self.assertEqual(receipt["schema"], "STEP4_FAMILY003_EFFECTIVE_SOURCE_V9")
        sources = receipt["effective_source_sha256"]
        self.assertEqual(len(sources), 2943)
        self.assertEqual({m for m, sha in sources.items() if upstream["source_sha256"][m] != sha},
                         {port.MODULE, port.SMOOTHING, port.FREQUENCY, port.GLOBAL_ENCODING,
                          port.ROW_CAPS, port.SMOOTH_TESTS, port.CUSP_HEIGHT, port.COMPACT_ENERGY,
                          port.SEED_HEIGHT, port.CONJUGATE_CUSP})
        self.assertEqual(sources[port.FREQUENCY], row["after_sha256"])
        global_encoding = port.global_encoding_manifest()
        self.assertEqual(sources[port.GLOBAL_ENCODING], global_encoding["after_sha256"])
        self.assertEqual(receipt["global_encoding_manifest_sha256"], port.GLOBAL_ENCODING_SHA256)
        smooth = port.smooth_tests_manifest()
        self.assertEqual(sources[port.SMOOTH_TESTS], smooth["after_sha256"])
        self.assertEqual(receipt["smooth_tests_manifest_sha256"], port.SMOOTH_TESTS_SHA256)
        cusp = port.cusp_height_manifest()
        self.assertEqual(sources[port.CUSP_HEIGHT], cusp["after_sha256"])
        self.assertEqual(receipt["cusp_height_manifest_sha256"], port.CUSP_HEIGHT_SHA256)
        energy = port.compact_energy_manifest()
        self.assertEqual(sources[port.COMPACT_ENERGY], energy["after_sha256"])
        self.assertEqual(receipt["compact_energy_manifest_sha256"], port.COMPACT_ENERGY_SHA256)
        self.assertEqual(energy["parent_effective_source_schema"], "STEP4_FAMILY003_EFFECTIVE_SOURCE_V7")
        v8_sources = dict(sources)
        for coordinate, field, expected_digest in (
                (port.seed_height_manifest(), "seed_height_manifest_sha256", port.SEED_HEIGHT_SHA256),
                (port.conjugate_cusp_manifest(), "conjugate_cusp_manifest_sha256", port.CONJUGATE_CUSP_SHA256)):
            self.assertEqual(receipt[field], expected_digest)
            self.assertEqual(sources[coordinate["module"]], coordinate["after_sha256"])
            self.assertEqual(port.digest(port.record_bytes(sources)), coordinate["effective_inventory_sha256"])
            self.assertEqual(coordinate["parent_effective_source_schema"], "STEP4_FAMILY003_EFFECTIVE_SOURCE_V8")
            self.assertEqual(coordinate["parent_effective_inventory_sha256"], energy["effective_inventory_sha256"])
            v8_sources[coordinate["module"]] = coordinate["before_sha256"]
        self.assertEqual(receipt["parent_effective_source_schema"], "STEP4_FAMILY003_EFFECTIVE_SOURCE_V8")
        self.assertEqual(receipt["parent_effective_inventory_sha256"], port.digest(port.record_bytes(v8_sources)))
        self.assertEqual(port.digest(port.record_bytes(v8_sources)), energy["effective_inventory_sha256"])
        parent_sources = dict(v8_sources, **{port.COMPACT_ENERGY: energy["before_sha256"]})
        self.assertEqual(port.digest(port.record_bytes(parent_sources)), cusp["effective_inventory_sha256"])
        self.assertEqual(port.digest(port.record_bytes(parent_sources)), energy["parent_effective_inventory_sha256"])
        parent_sources[port.CUSP_HEIGHT] = cusp["before_sha256"]
        self.assertEqual(port.digest(port.record_bytes(parent_sources)), smooth["effective_inventory_sha256"])
        parent_sources[port.SMOOTH_TESTS] = smooth["before_sha256"]
        self.assertEqual(port.digest(port.record_bytes(parent_sources)),
                         port.row_caps_manifest()["effective_inventory_sha256"])
        for field in ("module", "revision", "lakefile_sha256", "source_modules", "source_sha256"):
            bad = copy.deepcopy(upstream)
            if field == "source_modules":
                bad[field].pop()
            elif field == "source_sha256":
                bad[field]["PrimeNumberTheoremAnd.Fourier"] = "a" * 64
            else:
                bad[field] = "other"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "upstream inventory"):
                port.external_receipt(bad, {})

    def test_finite_coordinates_and_drift(self):
        port = self.port
        caps = port.row_caps_manifest()
        sample = " ".join(f"(contDiff_apply ℝ ℝ {i})" for i in [0, 1, 2, 2]).encode()
        target = sample.replace("ℝ ℝ".encode(), "ℝ (fun _ : Fin 3 => ℝ)".encode())
        def fixture(raw):
            return dict(caps, before_git_blob=port.blob(raw), before_sha256=port.digest(raw),
                        after_git_blob=port.blob(target), after_sha256=port.digest(target))
        self.assertEqual(port.coordinate_transform(sample, fixture(sample)), target)
        with self.assertRaisesRegex(ValueError, "preimage"):
            port.coordinate_transform(sample, caps)
        with self.assertRaisesRegex(ValueError, "coordinates"):
            drift = sample.replace(b" 1)", b" 2)")
            port.coordinate_transform(drift, fixture(drift))
        with self.assertRaisesRegex(ValueError, "postimage"):
            port.coordinate_transform(sample, dict(fixture(sample), after_sha256="0" * 64))

    def test_oai_singleton_transform_and_staging_are_exact(self):
        port = self.port
        overlays, original_hashes, expected = {}, {}, {}
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp).resolve()
            original, effective = base / "source", base / "overlay"
            for row, field in ((port.frequency_manifest(), "product"),
                               (port.global_encoding_manifest(), "element"),
                               (port.smooth_tests_manifest(), "element")):
                module, element = row["module"], row[field]
                before = ("Ideal.span {" + element + "}").encode()
                after = ("Ideal.span (Singleton.singleton (" + element + ") : Set O)").encode()
                with self.assertRaisesRegex(ValueError, "preimage"):
                    port.singleton_transform(before, row, element)  # A fragment is never the full upstream file.
                sample = dict(row, before_git_blob=port.blob(before), before_sha256=port.digest(before),
                              after_git_blob=port.blob(after), after_sha256=port.digest(after))
                with self.assertRaisesRegex(ValueError, "preimage"):
                    port.singleton_transform(after, sample, element)
                with self.assertRaisesRegex(ValueError, "postimage"):
                    port.singleton_transform(before, dict(sample, after_sha256="f" * 64), element)
                path = original / row["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(before)
                overlays[module] = (sample, element)
                original_hashes[module] = port.digest(before)
                expected[module] = port.digest(after)
            port.stage_oai(original, effective, {"source_sha256": original_hashes}, overlays)
            port.verify_oai(original, original_hashes)
            port.verify_oai(effective, expected)
            extra = effective / "Unreviewed.lean"
            extra.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "unexpected OAI"):
                port.verify_oai(effective, expected)
            extra.unlink()
            (effective / row["path"]).write_bytes(before)
            with self.assertRaisesRegex(ValueError, "effective OAI sources changed"):
                port.verify_oai(effective, expected)

    def test_cusp_height_coordinate_transform_and_staging(self):
        port = self.port
        row = port.cusp_height_manifest()
        before = row["replacement"]["before"].encode()
        after = row["replacement"]["after"].encode()
        sample = dict(row, before_git_blob=port.blob(before), before_sha256=port.digest(before),
                      after_git_blob=port.blob(after), after_sha256=port.digest(after))
        with self.assertRaisesRegex(ValueError, "preimage"):
            port.cusp_height_transform(before, row)  # A fragment is not the authenticated file.
        self.assertEqual(port.cusp_height_transform(before, sample), after)
        for value in (after, before + b"\n"):
            with self.assertRaisesRegex(ValueError, "preimage"):
                port.cusp_height_transform(value, sample)
        with self.assertRaisesRegex(ValueError, "coordinate count"):
            port.cusp_height_transform(before, dict(sample, replacement={**row["replacement"], "count": 2}))
        with self.assertRaisesRegex(ValueError, "postimage"):
            port.cusp_height_transform(before, dict(sample, after_sha256="0" * 64))
        with tempfile.TemporaryDirectory() as work:
            original, effective = Path(work).resolve() / "source", Path(work).resolve() / "overlay"
            source = original / row["path"]
            source.parent.mkdir(parents=True)
            source.write_bytes(before)
            port.stage_oai(original, effective, {"source_sha256": {port.CUSP_HEIGHT: port.digest(before)}},
                           {port.CUSP_HEIGHT: (sample, None)})
            port.verify_oai(original, {port.CUSP_HEIGHT: port.digest(before)})
            port.verify_oai(effective, {port.CUSP_HEIGHT: port.digest(after)})

    def test_compact_energy_indicator_transport_and_staging(self):
        port = self.port
        row = port.compact_energy_manifest()
        old, new = (row["replacement"][key].encode() for key in ("before", "after"))
        before, after = b"\n".join([old] * 2), b"\n".join([new] * 2)
        sample = dict(row, before_git_blob=port.blob(before), before_sha256=port.digest(before),
                      after_git_blob=port.blob(after), after_sha256=port.digest(after))
        with self.assertRaisesRegex(ValueError, "preimage"):
            port.compact_energy_transform(before, row)  # Fragments cannot replace the pinned upstream file.
        self.assertEqual(port.compact_energy_transform(before, sample), after)
        for value in (after, before + b"\n"):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "preimage"):
                port.compact_energy_transform(value, sample)
        for count in (1, 3):
            raw, target = b"\n".join([old] * count), b"\n".join([new] * count)
            widened = dict(sample, before_git_blob=port.blob(raw), before_sha256=port.digest(raw),
                           after_git_blob=port.blob(target), after_sha256=port.digest(target),
                           replacement={**row["replacement"], "count": count})
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, "indicator count"):
                port.compact_energy_transform(raw, widened)
        with self.assertRaisesRegex(ValueError, "postimage"):
            port.compact_energy_transform(before, dict(sample, after_sha256="0" * 64))
        with tempfile.TemporaryDirectory() as work:
            original, effective = Path(work).resolve() / "source", Path(work).resolve() / "overlay"
            source = original / row["path"]
            source.parent.mkdir(parents=True)
            source.write_bytes(before)
            port.stage_oai(original, effective, {"source_sha256": {port.COMPACT_ENERGY: port.digest(before)}},
                           {port.COMPACT_ENERGY: (sample, None)})
            port.verify_oai(original, {port.COMPACT_ENERGY: port.digest(before)})
            port.verify_oai(effective, {port.COMPACT_ENERGY: port.digest(after)})
            (effective / row["path"]).write_bytes(before)
            with self.assertRaisesRegex(ValueError, "effective OAI sources changed"):
                port.verify_oai(effective, {port.COMPACT_ENERGY: port.digest(after)})

    def test_compact_energy_manifest_and_parent_inventory_cannot_drift(self):
        from unittest.mock import patch
        port = self.port
        row = port.compact_energy_manifest()
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            data = (port.HERE / port.COMPACT_ENERGY_MANIFEST).read_bytes()
            (directory / port.COMPACT_ENERGY_MANIFEST).write_bytes(data + b"\n")
            with patch.object(port, "HERE", directory), self.assertRaisesRegex(ValueError, "manifest changed"):
                port.compact_energy_manifest()
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        for field in ("parent_effective_inventory_sha256", "original_revision", "original_tree"):
            bad = dict(row, **{field: "unreviewed"})
            with self.subTest(field=field), patch.object(port, "compact_energy_manifest", return_value=bad), \
                    self.assertRaisesRegex(ValueError, "CompactEnergyFamilies parent inventory"):
                port.external_receipt(upstream, {})
        for field, failure in (("before_sha256", "CompactEnergyFamilies source differs"),
                               ("after_sha256", "effective inventory differs")):
            bad = dict(row, **{field: "0" * 64})
            with self.subTest(field=field), patch.object(port, "compact_energy_manifest", return_value=bad), \
                    self.assertRaisesRegex(ValueError, failure):
                port.external_receipt(upstream, {})

    def coordinate_sources(self):
        port = self.port
        for slug, row in (("seed-height", port.seed_height_manifest()),
                          ("conjugate-cusp-profiles", port.conjugate_cusp_manifest())):
            data = (port.HERE / "evidence" / (slug + "-preimage.lean.txt")).read_bytes()
            yield row, data

    def test_remaining_coordinates_preserve_complete_headers_and_staged_sources(self):
        port = self.port
        overlays, original_hashes, expected = {}, {}, {}
        with tempfile.TemporaryDirectory() as work:
            original, effective = Path(work).resolve() / "source", Path(work).resolve() / "overlay"
            for row, before in self.coordinate_sources():
                after = port.coordinate_family_transform(before, row)
                self.assertEqual(port.blob(before), row["before_git_blob"])
                self.assertEqual(port.blob(after), row["after_git_blob"])
                headers = port.declaration_headers(before)
                self.assertEqual(len(headers), row["declaration_headers_unchanged"])
                self.assertEqual(port.digest(port.record_bytes(headers)), row["declaration_headers_sha256"])
                self.assertEqual(port.declaration_headers(after), headers)
                for edit in row["replacements"]:
                    self.assertEqual(before.count(edit["before"].encode()), 1)
                    self.assertEqual(after.count(edit["after"].encode()), 1)
                    self.assertNotIn(edit["before"].encode(), after)
                path = original / row["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(before)
                overlays[row["module"]] = (row, None)
                original_hashes[row["module"]] = row["before_sha256"]
                expected[row["module"]] = row["after_sha256"]
            port.stage_oai(original, effective, {"source_sha256": original_hashes}, overlays)
            port.verify_oai(original, original_hashes)
            port.verify_oai(effective, expected)
            (effective / row["path"]).write_bytes(before)
            with self.assertRaisesRegex(ValueError, "effective OAI sources changed"):
                port.verify_oai(effective, expected)

    def test_remaining_coordinates_reject_source_edit_and_header_drift(self):
        port = self.port
        for row, before in self.coordinate_sources():
            with self.subTest(module=row["module"]):
                after = port.coordinate_family_transform(before, row)
                for invalid in (before + b"\n", after, row["replacements"][0]["before"].encode()):
                    with self.assertRaisesRegex(ValueError, "preimage"):
                        port.coordinate_family_transform(invalid, row)
                with self.assertRaisesRegex(ValueError, "postimage"):
                    port.coordinate_family_transform(before, dict(row, after_sha256="0" * 64))
                edits = row["replacements"]
                for changed in (edits[:-1], edits + [edits[0]],
                                [{**edits[0], "count": 2}, *edits[1:]],
                                [{**edits[0], "after": edits[0]["after"].replace("Fin 3", "Fin 4")}, *edits[1:]]):
                    with self.assertRaisesRegex(ValueError, "edit scope"):
                        port.coordinate_family_transform(before, dict(row, replacements=changed))
                for count in (0, 2):
                    old = edits[0]["before"].encode()
                    drift = before.replace(old, old * count)
                    fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                    with self.assertRaisesRegex(ValueError, "application count"):
                        port.coordinate_family_transform(drift, fixture)
                # Even a recomputed preimage digest cannot authorize a different
                # declaration or an unrelated body edit under the fixed manifest.
                first_header = port.declaration_headers(before)[0].encode()
                drift = before.replace(first_header, first_header + b" (unreviewed : True)", 1)
                fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                with self.assertRaisesRegex(ValueError, "declaration headers differ"):
                    port.coordinate_family_transform(drift, fixture)
                drift = before + b"\n-- unrelated edit\n"
                fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                with self.assertRaisesRegex(ValueError, "postimage"):
                    port.coordinate_family_transform(drift, fixture)

    def test_remaining_coordinate_manifests_and_v8_inventory_cannot_drift(self):
        from unittest.mock import patch
        port = self.port
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        for name, loader in ((port.SEED_HEIGHT_MANIFEST, "seed_height_manifest"),
                             (port.CONJUGATE_CUSP_MANIFEST, "conjugate_cusp_manifest")):
            row = getattr(port, loader)()
            with self.subTest(module=row["module"]):
                with tempfile.TemporaryDirectory() as work:
                    directory = Path(work)
                    (directory / name).write_bytes((port.HERE / name).read_bytes() + b"\n")
                    with patch.object(port, "HERE", directory), self.assertRaisesRegex(ValueError, "manifest changed"):
                        getattr(port, loader)()
                for field in ("parent_effective_inventory_sha256", "original_revision", "original_tree"):
                    bad = dict(row, **{field: "unreviewed"})
                    with self.subTest(field=field), patch.object(port, loader, return_value=bad), \
                            self.assertRaisesRegex(ValueError, "coordinate parent inventory"):
                        port.external_receipt(upstream, {})
                for field, failure in (("before_sha256", "coordinate source differs"),
                                       ("after_sha256", "coordinate effective inventory"),
                                       ("effective_inventory_sha256", "coordinate effective inventory")):
                    bad = dict(row, **{field: "0" * 64})
                    with self.subTest(field=field), patch.object(port, loader, return_value=bad), \
                            self.assertRaisesRegex(ValueError, failure):
                        port.external_receipt(upstream, {})

    def quasi_sources(self):
        port = self.port
        for row in (port.kubota_character_manifest(), *port.quasi_consumers_manifest()["rows"]):
            yield row, (port.HERE / row["preimage_evidence"]).read_bytes()

    def test_v10_reconstructs_exact_v9_then_only_registered_compatibility_delta(self):
        port = self.port
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        original = copy.deepcopy(upstream)
        identity = {"head": "test", "tree": "fixture", "proof_acceptance": True, "canonical_admission": True}
        parent = port.external_receipt_v9(upstream, identity)
        receipt = port.external_receipt(upstream, identity)
        self.assertEqual(upstream, original)
        self.assertEqual(parent["schema"], "STEP4_FAMILY003_EFFECTIVE_SOURCE_V9")
        self.assertEqual(parent["source_change_count"], 10)
        self.assertEqual(port.digest(port.record_bytes(parent["effective_source_sha256"])), port.V9_INVENTORY_SHA256)
        self.assertEqual(receipt["schema"], "STEP4_FAMILY003_EFFECTIVE_SOURCE_V10")
        self.assertEqual(receipt["source_change_count"], 31)
        self.assertEqual(receipt["parent_effective_source_schema"], parent["schema"])
        self.assertEqual(receipt["parent_effective_inventory_sha256"], port.V9_INVENTORY_SHA256)
        self.assertEqual(receipt["parent_effective_source_receipt_sha256"], port.digest(port.record_bytes(parent)))
        self.assertEqual(receipt["kubota_character_manifest_sha256"], port.KUBOTA_CHARACTER_SHA256)
        self.assertEqual(receipt["quasi_consumers_manifest_sha256"], port.QUASI_CONSUMERS_SHA256)
        self.assertEqual(receipt["singleton_continuation_manifest_sha256"], port.SINGLETON_CONTINUATION_SHA256)
        self.assertEqual(receipt["status"], "APPLIED_SOURCE_ONLY")
        self.assertFalse(receipt["proof_acceptance"])
        self.assertFalse(receipt["canonical_admission"])
        sources = receipt["effective_source_sha256"]
        self.assertEqual(len(sources), 2943)
        self.assertEqual(sum(upstream["source_sha256"][m] != h for m, h in sources.items()), 31)
        self.assertEqual({m for m, h in sources.items() if h != parent["effective_source_sha256"][m]},
                         set(port.QUASI_EDITS) | set(port.SINGLETON_CONTINUATION_EDITS))
        self.assertEqual(port.digest(port.record_bytes(sources)),
                         port.kubota_character_manifest()["effective_inventory_sha256"])
        self.assertEqual(port.digest(port.record_bytes(sources)),
                         port.quasi_consumers_manifest()["effective_inventory_sha256"])
        self.assertEqual(port.digest(port.record_bytes(sources)),
                         port.singleton_continuation_manifest()["effective_inventory_sha256"])
        for row, _ in self.quasi_sources():
            self.assertEqual(sources[row["module"]], row["after_sha256"])
            self.assertEqual(parent["effective_source_sha256"][row["module"]], row["before_sha256"])

    def test_quasi_complete_sources_headers_and_dispatch_are_preserved(self):
        port = self.port
        overlays, original_hashes, expected = {}, {}, {}
        header_count, replacement_count = 0, 0
        with tempfile.TemporaryDirectory() as work:
            original, effective = Path(work).resolve() / "source", Path(work).resolve() / "overlay"
            for row, before in self.quasi_sources():
                after = port.quasi_transform(before, row)
                self.assertEqual(port.blob(before), row["before_git_blob"])
                self.assertEqual(port.blob(after), row["after_git_blob"])
                self.assertEqual(port.declaration_headers(before), port.declaration_headers(after))
                header_count += len(port.declaration_headers(before))
                for edit in row["replacements"]:
                    replacement_count += edit["count"]
                    self.assertEqual(before.count(edit["before"].encode()), edit["count"])
                    self.assertNotIn(edit["before"].encode(), after)
                path = original / row["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(before)
                overlays[row["module"]] = (row, None)
                original_hashes[row["module"]] = row["before_sha256"]
                expected[row["module"]] = row["after_sha256"]
            self.assertEqual(header_count, 376)
            self.assertEqual(replacement_count, 18)
            port.stage_oai(original, effective, {"source_sha256": original_hashes}, overlays)
            port.verify_oai(original, original_hashes)
            port.verify_oai(effective, expected)
            extra = effective / "Unregistered.lean"
            extra.write_bytes(b"-- unregistered staged module\n")
            with self.assertRaisesRegex(ValueError, "unexpected OAI overlay file"):
                port.verify_oai(effective, expected)
            extra.unlink()
            (effective / row["path"]).write_bytes(before)
            with self.assertRaisesRegex(ValueError, "effective OAI sources changed"):
                port.verify_oai(effective, expected)

    def test_quasi_rejects_bad_preimages_postimages_headers_and_edit_counts(self):
        port = self.port
        for row, before in self.quasi_sources():
            with self.subTest(module=row["module"]):
                after = port.quasi_transform(before, row)
                for invalid in (before + b"\n", after, row["replacements"][0]["before"].encode()):
                    with self.assertRaisesRegex(ValueError, "preimage"):
                        port.quasi_transform(invalid, row)
                for field in ("after_git_blob", "after_sha256"):
                    with self.assertRaisesRegex(ValueError, "postimage"):
                        port.quasi_transform(before, dict(row, **{field: "0" * 64}))
                edits = row["replacements"]
                for changed in (edits[:-1], edits + [edits[0]],
                                [{**edits[0], "count": edits[0]["count"] + 1}, *edits[1:]],
                                [{**edits[0], "after": "unreviewed"}, *edits[1:]]):
                    with self.assertRaisesRegex(ValueError, "edit scope"):
                        port.quasi_transform(before, dict(row, replacements=changed))
                old = edits[0]["before"].encode()
                for replacement in (b"", old + old):
                    drift = before.replace(old, replacement, 1)
                    fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                    with self.assertRaisesRegex(ValueError, "application count"):
                        port.quasi_transform(drift, fixture)
                first_header = port.declaration_headers(before)[0].encode()
                drift = before.replace(first_header, first_header + b" (unreviewed : True)", 1)
                fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                with self.assertRaisesRegex(ValueError, "declaration headers differ"):
                    port.quasi_transform(drift, fixture)
                drift = before + b"\n-- unrelated edit\n"
                fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                with self.assertRaisesRegex(ValueError, "postimage"):
                    port.quasi_transform(drift, fixture)

    def test_quasi_manifests_and_v9_parent_inventory_cannot_drift(self):
        from unittest.mock import patch
        port = self.port
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        for name, loader in ((port.KUBOTA_CHARACTER_MANIFEST, "kubota_character_manifest"),
                             (port.QUASI_CONSUMERS_MANIFEST, "quasi_consumers_manifest")):
            row = getattr(port, loader)()
            with self.subTest(manifest=name):
                with tempfile.TemporaryDirectory() as work:
                    directory = Path(work)
                    (directory / name).write_bytes((port.HERE / name).read_bytes() + b"\n")
                    with patch.object(port, "HERE", directory), self.assertRaisesRegex(ValueError, "manifest changed"):
                        getattr(port, loader)()
                for field in ("parent_effective_source_schema", "parent_effective_inventory_sha256",
                              "original_revision", "original_tree"):
                    bad = dict(row, **{field: "unreviewed"})
                    with self.subTest(field=field), patch.object(port, loader, return_value=bad), \
                            self.assertRaisesRegex(ValueError, "V10 parent inventory"):
                        port.external_receipt(upstream, {})
                bad = dict(row, effective_inventory_sha256="0" * 64)
                with patch.object(port, loader, return_value=bad), \
                        self.assertRaisesRegex(ValueError, "V10 effective inventory"):
                    port.external_receipt(upstream, {})
        row = port.kubota_character_manifest()
        for field, failure in (("before_sha256", "V10 source differs"),
                               ("after_sha256", "V10 effective inventory")):
            with patch.object(port, "kubota_character_manifest", return_value=dict(row, **{field: "0" * 64})), \
                    self.assertRaisesRegex(ValueError, failure):
                port.external_receipt(upstream, {})

    def test_source_only_v10_receipt_cannot_be_promoted_or_replaced(self):
        from unittest.mock import patch
        port = self.port
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        receipt = port.external_receipt(upstream, {})
        mutations = {"proof_acceptance": True, "canonical_admission": True,
                     "status": "COMPILER_ACCEPTED", "schema": "STEP4_FAMILY003_EFFECTIVE_SOURCE_V9",
                     "parent_effective_source_receipt_sha256": "0" * 64}
        with tempfile.TemporaryDirectory() as work:
            out = Path(work)
            (out / "upstream.json").write_bytes(port.record_bytes(upstream))
            for field, value in mutations.items():
                (out / "external-compatibility.json").write_bytes(port.record_bytes(dict(receipt, **{field: value})))
                with self.subTest(field=field), patch.object(port, "original"), \
                        self.assertRaisesRegex(ValueError, "effective-source receipt mismatch"):
                    port.verify(out / "stage", out, out / "config", {"RellichKondrachov": out}, upstream, {})

    def singleton_continuation_sources(self):
        port = self.port
        for row in port.singleton_continuation_manifest()["rows"]:
            yield row, (port.HERE / row["preimage_evidence"]).read_bytes()

    def test_singleton_continuation_preserves_elements_and_all_registered_headers(self):
        port = self.port
        source_count, site_count, unchanged, refined = 0, 0, 0, []
        for row, before in self.singleton_continuation_sources():
            after = port.singleton_continuation_transform(before, row)
            source_count += 1
            unchanged += row["declaration_headers_literal_unchanged"]
            for edit in row["replacements"]:
                site_count += edit["count"]
                self.assertEqual(before.count(edit["before"].encode()), edit["count"])
                self.assertNotIn(edit["before"].encode(), after)
                element = edit["before"].removeprefix("Ideal.span {").removesuffix("}")
                self.assertEqual(edit["after"], "Ideal.span (Singleton.singleton (" + element + ") : Set _)")
            actual_headers = port.declaration_headers(before)
            for edit in row["replacements"]:
                actual_headers = [header.replace(edit["before"], edit["after"]) for header in actual_headers]
            self.assertEqual(actual_headers, port.declaration_headers(after))
            for item in row["header_refinements"]:
                refined.append((row["module"], item["declaration"]))
                self.assertEqual(port.digest(item["before_header"].encode()), item["before_sha256"])
                self.assertEqual(port.digest(item["after_header"].encode()), item["after_sha256"])
                self.assertIn(item["before_header"], port.declaration_headers(before))
                self.assertIn(item["after_header"], port.declaration_headers(after))
        self.assertEqual((source_count, site_count, unchanged), (13, 24, 124))
        self.assertEqual(refined, [("OAI.NumberTheory.DirichletL.Moments.FirstMixedRightTransport", name)
                                  for name in ("swapped_modulus_factor", "right_modulus")])

    def test_singleton_continuation_staging_rejects_extra_or_unrepaired_sources(self):
        port = self.port
        overlays, original_hashes, expected = {}, {}, {}
        with tempfile.TemporaryDirectory() as work:
            original, effective = Path(work).resolve() / "source", Path(work).resolve() / "overlay"
            for row, before in self.singleton_continuation_sources():
                path = original / row["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(before)
                overlays[row["module"]] = (row, None)
                original_hashes[row["module"]] = row["before_sha256"]
                expected[row["module"]] = row["after_sha256"]
            port.stage_oai(original, effective, {"source_sha256": original_hashes}, overlays)
            port.verify_oai(original, original_hashes)
            port.verify_oai(effective, expected)
            extra = effective / "Unregistered.txt"
            extra.write_bytes(b"not part of any compiler inventory")
            with self.assertRaisesRegex(ValueError, "unexpected OAI overlay file"):
                port.verify_oai(effective, expected)
            extra.unlink()
            (effective / row["path"]).write_bytes(before)
            with self.assertRaisesRegex(ValueError, "effective OAI sources changed"):
                port.verify_oai(effective, expected)

    def test_singleton_continuation_rejects_unregistered_edits_and_header_refinements(self):
        port = self.port
        for row, before in self.singleton_continuation_sources():
            with self.subTest(module=row["module"]):
                for invalid in (before + b"\n", port.singleton_continuation_transform(before, row)):
                    with self.assertRaisesRegex(ValueError, "preimage"):
                        port.singleton_continuation_transform(invalid, row)
                edits = row["replacements"]
                for changed in (edits[:-1], edits + [edits[0]],
                                [{**edits[0], "count": edits[0]["count"] + 1}, *edits[1:]],
                                [{**edits[0], "after": edits[0]["after"].replace("Set _", "Set O")}, *edits[1:]]):
                    with self.assertRaisesRegex(ValueError, "edit scope"):
                        port.singleton_continuation_transform(before, dict(row, replacements=changed))
                old = edits[0]["before"].encode()
                for replacement in (b"", old + old):
                    drift = before.replace(old, replacement, 1)
                    fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                    with self.assertRaises(ValueError):
                        port.singleton_continuation_transform(drift, fixture)
                first_header = port.declaration_headers(before)[0].encode()
                drift = before.replace(first_header, first_header + b" (unreviewed : True)", 1)
                fixture = dict(row, before_git_blob=port.blob(drift), before_sha256=port.digest(drift))
                with self.assertRaisesRegex(ValueError, "declaration headers differ"):
                    port.singleton_continuation_transform(drift, fixture)
                for field, failure in (("after_sha256", "postimage"),
                                       ("after_declaration_headers_sha256", "declaration headers changed")):
                    with self.assertRaisesRegex(ValueError, failure):
                        port.singleton_continuation_transform(before, dict(row, **{field: "0" * 64}))
                with self.assertRaisesRegex(ValueError, "unregistered singleton declaration-header refinement"):
                    port.singleton_continuation_transform(before, dict(row, notation_only_header_changes=["unreviewed"]))
                if row["header_refinements"]:
                    changed = copy.deepcopy(row)
                    changed["header_refinements"][0]["after_sha256"] = "0" * 64
                    with self.assertRaisesRegex(ValueError, "unregistered singleton declaration-header refinement"):
                        port.singleton_continuation_transform(before, changed)

    def test_singleton_continuation_manifest_parent_and_final_inventory_cannot_drift(self):
        from unittest.mock import patch
        port = self.port
        row = port.singleton_continuation_manifest()
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            (directory / port.SINGLETON_CONTINUATION_MANIFEST).write_bytes(
                (port.HERE / port.SINGLETON_CONTINUATION_MANIFEST).read_bytes() + b"\n")
            with patch.object(port, "HERE", directory), self.assertRaisesRegex(ValueError, "manifest changed"):
                port.singleton_continuation_manifest()
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        for field in ("parent_effective_source_schema", "parent_effective_inventory_sha256",
                      "original_revision", "original_tree"):
            with patch.object(port, "singleton_continuation_manifest", return_value=dict(row, **{field: "unreviewed"})), \
                    self.assertRaisesRegex(ValueError, "V10 parent inventory"):
                port.external_receipt(upstream, {})
        for field in ("before_sha256", "after_sha256"):
            changed = copy.deepcopy(row)
            changed["rows"][0][field] = "0" * 64
            with patch.object(port, "singleton_continuation_manifest", return_value=changed), self.assertRaises(ValueError):
                port.external_receipt(upstream, {})

    def test_complete_v10_audit_accounts_for_every_authenticated_module(self):
        port = self.port
        report = json.loads((port.HERE / "evidence/family003-compatibility-audit-v10.json").read_bytes())
        upstream = json.loads((checks.VERIFY / "gwin-review-20261209/family003-upstream.json").read_bytes())
        upstream["lakefile_sha256"] = port.frequency_manifest()["original_config_sha256"]
        current = port.external_receipt(upstream, {})
        inventory = report["module_inventory"]
        self.assertEqual(len(inventory), 2943)
        self.assertEqual(len({row["module"] for row in inventory}), 2943)
        self.assertEqual({row["module"]: row["original_sha256"] for row in inventory}, upstream["source_sha256"])
        self.assertEqual({row["module"]: row["effective_sha256"] for row in inventory}, current["effective_source_sha256"])
        self.assertEqual(report["source_counts_by_library"], {"OAI": 2924, "RellichKondrachov": 15, "PrimeNumberTheoremAnd": 4})
        self.assertEqual(report["audit_driver_sha256"], port.digest((port.HERE / "audit.py").read_bytes()))
        self.assertEqual(report["source_closure_driver_sha256"], port.digest((checks.VERIFY / "qualify_family003.py").read_bytes()))
        self.assertEqual(report["parent_effective_inventory_sha256"], port.V9_INVENTORY_SHA256)
        self.assertEqual(report["effective_inventory_sha256"], port.digest(port.record_bytes(current["effective_source_sha256"])))
        self.assertEqual((report["all_source_changes"], report["new_v10_source_changes"]), (31, 21))
        self.assertEqual((report["new_v10_declaration_headers_literal_unchanged"],
                          report["new_v10_declaration_headers_notation_refined"]), (500, 2))
        self.assertEqual(report["contextual_singleton_qualification"], port.singleton_continuation_manifest()["diagnostic"])
        remaining = report["effective_multiline_singleton_candidates"]
        self.assertEqual(len(remaining), 6)
        self.assertTrue(all(row["classification"] == "ORIGINAL_CONTEXTUAL_PARSER_PASS_PRESERVED_UNCHANGED"
                            for row in remaining))
        changed_oai = {m for m, sha in current["effective_source_sha256"].items()
                       if m.startswith("OAI.") and sha != upstream["source_sha256"][m]}
        self.assertEqual(len(report["edited_oai_preflight_dependency_order"]), 29)
        self.assertEqual(set(report["edited_oai_preflight_dependency_order"]), changed_oai)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["canonical_admission"])

    def test_compatibility_audit_ignores_nested_comments_and_strings_without_losing_positions(self):
        import importlib.util
        import sys
        from unittest.mock import patch
        port = self.port
        spec = importlib.util.spec_from_file_location("family003_compatibility_audit_control", port.HERE / "audit.py")
        audit = importlib.util.module_from_spec(spec)
        with patch.dict(sys.modules, {"rellich": port}):
            spec.loader.exec_module(audit)
        ignored = '/- Ideal.span {fake\n (fun x => x)} /- nested -/ -/\n-- Measure.QuasiMeasurePreserving\n"Ideal.span {string}"\n'
        real = 'Ideal.span {f (fun x => Ideal.span {x})\n  * y}\n'
        text = ignored + real
        masked = audit.code_only(text)
        self.assertEqual(len(masked), len(text))
        self.assertEqual([i for i, x in enumerate(masked) if x == "\n"],
                         [i for i, x in enumerate(text) if x == "\n"])
        rows = audit.singleton_candidates("Fixture", text)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["source_expression"], real.rstrip("\n"))
        self.assertEqual(rows[0]["character_start"], len(ignored))
        with self.assertRaisesRegex(ValueError, "unterminated"):
            audit.code_only('/- no ending')

    def test_oai_and_rellich_lake_mappings_use_only_the_reviewed_paths(self):
        from unittest.mock import patch
        import qualify  # install the verification package path
        import qualify_family003 as family
        with tempfile.TemporaryDirectory() as temp:
            stage = Path(temp)
            lakefile = checks.VERIFY / "s4q-review-20261209/evidence/source-stage/lakefile.toml"
            (stage / "lakefile.toml").write_bytes(lakefile.read_bytes())
            work = stage / ".family003"
            libraries = {"OAI": work / "upstream/lean", **{root: work / pkg for pkg, root in family.PACKAGES.items()}}
            with patch.object(family, "fetch_upstream", return_value=(libraries, {})):
                config, _, _ = family.replay_config(stage, stage)
            row = self.port.frequency_manifest()
            effective = self.port.external_configuration(config, stage, work / "rellich-lean435", row)
            self.assertEqual(effective, config.read_bytes().replace(b".family003/upstream/lean", b".family003/oai-lean435")
                             .replace(b".family003/rellich-kondrachov", b".family003/rellich-lean435"))
            with self.assertRaisesRegex(ValueError, "effective Family003 Lake config"):
                self.port.external_configuration(config, stage, work / "different", row)
            config.write_bytes(config.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "original Family003 Lake config"):
                self.port.external_configuration(config, stage, work / "rellich-lean435", row)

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

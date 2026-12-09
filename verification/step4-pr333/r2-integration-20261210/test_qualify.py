"""Fail-closed boundary controls for the supplemental execution driver.

No test fabricates a successful Lean run. Graph/receipt fixtures exercise the
rejection rules, while actual stock/alternate execution belongs to CI.
"""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("r2_execution_driver_controls", HERE / "qualify.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


class ExecutionControls(unittest.TestCase):
    def graph(self, root="Project.result", module="Zeta23.Step4Compression.Test"):
        return [{"name": root, "module": module, "kind": "THEOREM", "type_refs": ["True"],
                 "value_refs": ["True.intro"], "structural_refs": [], "instance_refs": []},
                {"name": "True", "module": "Init.Prelude", "kind": "INDUCTIVE", "type_refs": [],
                 "value_refs": [], "structural_refs": ["True.intro"], "instance_refs": []},
                {"name": "True.intro", "module": "Init.Prelude", "kind": "CONSTRUCTOR", "type_refs": ["True"],
                 "value_refs": [], "structural_refs": [], "instance_refs": []}]

    def audit(self, rows, scope="physical-transfer", policy=None, footer=True):
        roots = [("Project.result", "Zeta23.Step4Compression.Test")]
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "graph.jsonl"
            content = list(rows)
            if footer:
                content.append({"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(rows),
                                "roots": [list(pair) for pair in roots]})
            path.write_text("".join(json.dumps(r) + "\n" for r in content))
            return gate.audit_graph(path, roots, [roots[0][1]], scope, policy)

    def test_complete_graph_requires_all_channels_and_resolves_cycles(self):
        result = self.audit(self.graph())
        self.assertEqual(result["declarations"], 3)
        self.assertEqual(result["roots"], {"Project.result": 3})
        self.assertEqual(set(result["edges"]), set(gate.CHANNELS))

    def test_missing_channel_footer_and_unresolved_edge_rejected(self):
        for mutation in ("channel", "footer", "edge", "instance", "extra"):
            rows = self.graph()
            if mutation == "channel":
                rows[0].pop("instance_refs")
            elif mutation == "edge":
                rows[0]["value_refs"] = ["missing"]
            elif mutation == "instance":
                rows[0]["instance_refs"] = ["hidden"]
            elif mutation == "extra":
                rows.append({**rows[1], "name": "Unreachable", "structural_refs": []})
            with self.subTest(mutation=mutation), self.assertRaises((ValueError, KeyError)):
                self.audit(rows, footer=mutation != "footer")

    def test_unknown_origin_custom_axiom_and_non_theorem_root_rejected(self):
        for field, value in (("module", "Unregistered.Source"), ("kind", "AXIOM"), ("kind", "DEFINITION")):
            rows = self.graph()
            rows[0][field] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.audit(rows)

    def test_scope_policy_preserves_retained_geometry_and_rejects_analytic_closing_route(self):
        rows = self.graph()
        rows[0]["value_refs"].append("Data.short_forms")
        rows[0]["value_refs"].sort()
        rows.append({**rows[0], "name": "Data.short_forms", "value_refs": [], "type_refs": []})
        self.audit(rows, "physical-transfer")
        with self.assertRaisesRegex(ValueError, "forbidden"):
            self.audit(rows, "s1-obstructions")

    def test_additional_required_inputs_and_forbidden_roots_are_enforced(self):
        with self.assertRaisesRegex(ValueError, "required actual"):
            self.audit(self.graph(), policy={"required_actual_inputs": ["missing.input"]})
        with self.assertRaisesRegex(ValueError, "forbidden"):
            self.audit(self.graph(), policy={"forbidden_exact_additions": ["True.intro"]})
        self.audit(self.graph(), policy={"required_actual_inputs": ["True.intro"]})

    def test_project_cone_is_dependency_ordered_and_cycles_fail(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name, text in (("Examples", "import Zeta23.Transfer\n"), ("Transfer", "import Zeta23.Base\n"),
                               ("Base", "import Mathlib\n")):
                path = root / "Zeta23" / (name + ".lean")
                path.parent.mkdir(exist_ok=True)
                path.write_text(text)
            self.assertEqual(gate.project_order(root, ["Zeta23.Examples"]),
                             ["Zeta23.Base", "Zeta23.Transfer", "Zeta23.Examples"])
            (root / "Zeta23/Base.lean").write_text("import Zeta23.Examples\n")
            with self.assertRaisesRegex(ValueError, "cycle"):
                gate.project_order(root, ["Zeta23.Examples"])
            with self.assertRaisesRegex(ValueError, "missing project"):
                gate.project_order(root, ["Zeta23.Absent"])

    def test_unrelated_failures_cannot_pass_negative_controls(self):
        for code, text in ((0, gate.checks.TYPE_FAILURE), (124, "timed out"),
                           (124, gate.checks.TYPE_FAILURE), (-9, gate.checks.TYPE_FAILURE),
                           (1, "unknown module prefix Mathlib\n" + gate.checks.TYPE_FAILURE),
                           (1, gate.checks.TYPE_FAILURE + "\n" + gate.checks.TYPE_MARKER)):
            with self.subTest(code=code, text=text), self.assertRaises(ValueError):
                gate.check_command_result(code, text, reject=gate.checks.TYPE_FAILURE)
        gate.check_command_result(1, gate.checks.TYPE_FAILURE, reject=gate.checks.TYPE_FAILURE)
        gate.check_command_result(1, gate.checks.TYPE_MARKER + "\n" + gate.checks.BINDER_FAILURE,
                                  reject=gate.checks.BINDER_FAILURE)

    def test_invalid_export_must_reach_the_forbidden_axiom_diagnostic(self):
        for code, text in ((1, "sandbox failure"), (0, "forbidden axiom sorryAx"),
                           (1, "forbidden axiom sorryAx\nYour solution is okay!")):
            with self.subTest(code=code, text=text), self.assertRaises(ValueError):
                gate.check_command_result(code, text, kernel_reject=True)
        gate.check_command_result(1, "forbidden axiom sorryAx", kernel_reject=True)

    def test_negative_record_cannot_relabel_itself_as_a_successful_positive(self):
        name = "packet-R2Probe.ControlWrongProposition.command.json"
        intended = {name: gate.checks.TYPE_FAILURE}
        command = {"exit_code": 0, "rejection_marker": None, "kernel_rejection": False}
        with self.assertRaisesRegex(ValueError, "authoritative control"):
            gate.validate_stock_command(name, command, "", intended)
        command.update(exit_code=1, rejection_marker=gate.checks.TYPE_FAILURE)
        gate.validate_stock_command(name, command, gate.checks.TYPE_FAILURE, intended)
        command["kernel_rejection"] = True
        with self.assertRaisesRegex(ValueError, "authoritative control"):
            gate.validate_stock_command(name, command, gate.checks.TYPE_FAILURE, intended)

    def test_empty_missing_extra_object_inventories_do_not_pass(self):
        mandatory = {"candidate-objects/M/C.olean", "retained-objects/R2Expected/F001.olean"}
        for recorded, actual in (({}, set()), ({"candidate-objects/M/C.olean": "hash"}, {"candidate-objects/M/C.olean"}),
                                 ({p: "hash" for p in mandatory}, mandatory | {"unrecorded.olean"})):
            with self.subTest(recorded=recorded), self.assertRaises(ValueError):
                gate.validate_object_population(mandatory, recorded, actual)
        gate.validate_object_population(mandatory, {p: "hash" for p in mandatory}, mandatory)

    def test_retention_includes_lean435_ir_signatures_and_optional_sidecars(self):
        with tempfile.TemporaryDirectory() as temporary:
            source, destination = Path(temporary) / "source", Path(temporary) / "retained"
            (source / "Project").mkdir(parents=True)
            extensions = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
            for suffix in extensions:
                (source / "Project" / ("Candidate" + suffix)).write_bytes(suffix.encode())
            files = {}
            gate.retain_objects(source, destination, "Project.Candidate", files)
            self.assertEqual({Path(p).name for p in files}, {"Candidate" + suffix for suffix in extensions})
            (source / "Project/Fixture.olean").write_bytes(b"fixture")
            gate.retain_objects(source, destination, "Project.Fixture", files)
            self.assertIn(str(destination / "Project/Fixture.olean"), files)

    def test_alternate_wrappers_export_each_exact_literal_root(self):
        rows = [{"root": "Actual.one", "expected": "Expected.one", "module": "Actual.Module", "fixture_module": "R2Expected.F001"},
                {"root": "Actual.two", "expected": "Expected.two", "module": "Actual.Module", "fixture_module": "R2Expected.F002"}]
        text = gate.alternate_wrapper(rows, True)
        self.assertIn("theorem r2_check_0 : Expected.one := @Actual.one", text)
        self.assertIn("theorem r2_check_1 : Expected.two := @Actual.two", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("import Actual.Module", gate.alternate_wrapper(rows, False))
        self.assertEqual(gate.alternate_config(rows)["theorem_names"], ["r2_check_0", "r2_check_1"])
        self.assertTrue(gate.alternate_config(rows)["enable_nanoda"])
        self.assertEqual(set(gate.alternate_config(rows)["permitted_axioms"]), gate.AXIOMS)

    def repeat_record(self):
        return {"head": "h", "tree": "t", "scope": "gwin-decay", "repeat": "a", "roots": ["x"],
                "candidate_modules": ["M.C"], "project_modules": ["M.C"], "registry_sha256": "r",
                "driver_sha256": "d", "generator_sha256": "g", "retained_objects": {"x.olean": "o"},
                "project_source_sha256": {"x.lean": "s"}, "axioms": {},
                "environment": {"compiler": "4.35.0", "packages": {"mathlib": "p"}, "configuration": {},
                                "dependency_objects": "CACHED_PACKAGE_OBJECTS_NOT_INDEPENDENTLY_REBUILT",
                                "compiler_file": {"sha256": "c"}}}

    def test_repeat_requires_distinct_execution_tags_and_exact_retained_bytes(self):
        a = self.repeat_record()
        b = copy.deepcopy(a)
        b["repeat"] = "b"
        gate.compare_records(a, b)
        for field, value in (("repeat", "a"), ("head", "other"), ("retained_objects", {"x.olean": "changed"}),
                             ("project_source_sha256", {"x.lean": "changed"})):
            changed = copy.deepcopy(b)
            changed[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                gate.compare_records(a, changed)

    def test_missing_or_unproven_runtime_receipt_is_not_authenticated(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "runtime-receipt.json"
            path.write_text(json.dumps({"schema": "S4Q_PINNED_LEAN_RUNTIME_AUTHENTICATION_V1", "status": "FAIL"}))
            with self.assertRaisesRegex(ValueError, "incomplete"):
                gate.validate_runtime(path, {"sha256": gate.COMPILER_SHA256}, live=False)

    def test_workflow_routes_each_scope_twice_and_separate_alternate_gate(self):
        workflow = (gate.REPO / ".github/workflows/step4-pr333-r2-composition.yml").read_text()
        scope_line = next(line for line in workflow.splitlines() if "scope: [" in line)
        scopes = json.loads(scope_line.split("scope:", 1)[1].strip())
        self.assertEqual(set(scopes), set(gate.probes.SCOPE_COUNTS))
        self.assertEqual(len(scopes), 15)
        self.assertIn('repeat: ["a", "b"]', workflow)
        self.assertIn("--require-alternate", workflow)
        self.assertIn("--runtime-receipt", workflow)
        self.assertIn("--head \"$SOURCE_SHA\"", workflow)
        self.assertNotIn("continue-on-error", workflow)


if __name__ == "__main__":
    unittest.main()

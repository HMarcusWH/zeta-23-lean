"""Fast source and diagnostic checks for the Step 4 assembly matrix."""
import re
import runpy
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from qualify_assembly import BASE, GROUPS, HYBRID, configuration
from qualify_paper import FROZEN, check_closure_markers, exact_type_probe
from intake_successor import MARKER
from s3_execution import build_module, git


class AssemblyChecks(unittest.TestCase):
    def test_paper_matrix_cli_resolves_filesystem_arguments(self):
        # Exercise the workflow entry point, including the weighted overlay.
        script = Path(__file__).with_name("qualify_assembly.py")
        for group in sorted(GROUPS):
            with self.subTest(group=group):
                argv = [str(script), group, "stage", "receipts/" + group]
                receipt = None
                if group == "weighted":
                    receipt = Path("receipts/paper-compatibility/source-effective.json")
                    argv.extend(["--source-receipt", str(receipt)])
                with patch.object(sys, "argv", argv), patch("qualify_paper.qualify") as qualify:
                    runpy.run_path(str(script), run_name="__main__")
                qualify.assert_called_once()
                self.assertEqual(qualify.call_args.args,
                                 (group, Path("stage").resolve(), (Path("receipts") / group).resolve()))
                self.assertEqual(qualify.call_args.kwargs["source_receipt"],
                                 receipt.resolve() if receipt else None)


    def test_spectral_terminal_spread_cut_and_retained_short_boundary(self):
        from qualify_assembly import ARITH, CONT, DIRECT_COVERAGE, ISOTYPIC, OLD, S3

        base = S3 + "riemannHypothesis_s3_projected_coverage"
        cuts = {root: (required, set(excluded))
                for root, required, excluded in configuration("spectral")[2]}
        # Literal names prevent a shared exclusion-list deletion from silently
        # weakening either spectral terminal's policy.
        forbidden = {
            "Data.enough_forms", "Data.finrank_rows_ne_zero",
            "Data.ramifiedColumns_fill_rows",
            "Filling.Fits.exists_translate_finrank_comap_le",
            "exists_few_translates", "Data.exists_family_covolumeSq_le",
            "Data.integral_forms_long", "star_inequality",
            "eventually_primeError_le_rpow",
        }
        for root in (base, base + "_isotypic"):
            required, excluded = cuts[root]
            self.assertTrue(forbidden <= excluded, root)
            self.assertTrue(set(OLD) <= excluded, root)
            self.assertNotIn("Data.short_forms", excluded)
            self.assertNotIn(CONT + "m48_retained_normalization_candidate", excluded)
            self.assertTrue(set(required).isdisjoint(excluded), root)
        self.assertEqual(cuts[base][0],
                         [DIRECT_COVERAGE, ARITH + "S34.exact_enough_of_source_spectral_coverage"])
        self.assertIn(ISOTYPIC, cuts[base][1])
        self.assertEqual(cuts[base + "_isotypic"][0],
                         [ISOTYPIC, S3 + "spectral_coverage_of_isotypic",
                          S3 + "coverage_of_block_tail_count"])
        self.assertIn(DIRECT_COVERAGE, cuts[base + "_isotypic"][1])
        self.assertEqual(cuts[base + "_direct"],
                         ([CONT + "m47_direct_enough_supplier_candidate"], set(OLD + [ISOTYPIC])))

    def test_spectral_terminal_cut_commands_cover_both_variants(self):
        import qualify_paper as paper
        from qualify_assembly import S3

        base = S3 + "riemannHypothesis_s3_projected_coverage"
        roots = [base, base + "_isotypic"]
        cuts = [cut for cut in configuration("spectral")[2] if cut[0] in roots]
        self.assertEqual({root for root, _, _ in cuts}, set(roots))
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory) / "stage"
            out = Path(directory) / "out"
            stage.mkdir()
            out.mkdir()
            complete = True

            def fake_run(_stage, _out, name, _command):
                log = out / (name + ".log")
                reported = roots if complete else roots[:1]
                log.write_text("\n".join("PAPER_CHECKED_CLOSURE " + root for root in reported)
                               if name == "dependency-cuts" else "")
                return log

            with patch.object(paper, "run", side_effect=fake_run):
                paper.check_dependencies(stage, out, cuts, "import " + S3 + "Terminal\n")
            generated = (out / "Dependencies.lean").read_text()
            for root, required, excluded in cuts:
                start = "OPICANativeTerminalAudit.closure " + chr(96) + root + ")"
                stop = 'logInfo "PAPER_CHECKED_CLOSURE ' + root + '"'
                block = generated.split(start, 1)[1].split(stop, 1)[0]
                for name in excluded:
                    self.assertIn("if deps.contains " + chr(96) + name +
                                  ' then throwError "excluded dependency ' + name + '"', block)
                for name in required:
                    self.assertIn("unless deps.contains " + chr(96) + name +
                                  ' do throwError "expected dependency ' + name + '"', block)
                self.assertNotIn("if deps.contains " + chr(96) + "Data.short_forms ", block)
            complete = False
            with patch.object(paper, "run", side_effect=fake_run):
                with self.assertRaisesRegex(ValueError, "incomplete dependency traversal"):
                    paper.check_dependencies(stage, out, cuts, "import " + S3 + "Terminal\n")
    def test_family003_receipts_detect_receiver_and_upstream_mutations(self):
        import qualify_family003 as family

        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            receiver = stage / "Receiver.lean"
            receiver.write_text("import Lean\n")
            recorded = family.receiver_sources(stage)
            work = stage / ".family003"
            upstream = work / "upstream" / "lean"
            patches = upstream / "patches"
            patches.mkdir(parents=True)
            (upstream / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
            manifest = upstream / "lake-manifest.json"
            manifest.write_text("{}\n")
            config = stage / "family003.toml"
            config.write_text('name = "fixture"\n')
            libraries = {"OAI": upstream}
            deps = {}
            for name, root in family.PACKAGES.items():
                libraries[root] = work / name
                patch_file = patches / f"{name}-lean4341.patch"
                patch_file.write_text(name)
                deps[name] = {"revision": "fakeHead", "patched_tree": "fakeTree",
                              "patch_sha256": family.sha256(patch_file)}
            module = family.module_path(libraries, family.PROOF_MODULE)
            module.parent.mkdir(parents=True)
            module.write_text("import Mathlib\n")
            hashes = family.source_closure(libraries)
            record = {"source_sha256": hashes, "lakefile_sha256": family.sha256(config),
                      "manifest_sha256": family.sha256(manifest), "dependencies": deps}
            mathlib = stage / ".lake/packages/mathlib"
            mathlib.mkdir(parents=True)
            (mathlib / "Cache.lean").write_text("import Lean\n")
            self.assertEqual(recorded, family.receiver_sources(stage))
            receiver.write_text("import Mathlib\n")
            self.assertNotEqual(recorded, family.receiver_sources(stage))
            receiver.write_text("import Lean\n")
            (stage / "Extra.lean").write_text("import Lean\n")
            self.assertNotEqual(recorded, family.receiver_sources(stage))

            def git_state(path, *args):
                if path == upstream.parent:
                    return family.OPENAI.encode()
                if path == mathlib:
                    return family.MATHLIB.encode()
                return b"fakeTree" if args == ("write-tree",) else b"fakeHead"

            with patch.object(family, "git_at", side_effect=git_state):
                family.verify_replay_sources(stage, config, libraries, record)
                module.write_text("import Mathlib\n-- changed after compilation\n")
                with self.assertRaisesRegex(ValueError, "compiled upstream source changed"):
                    family.verify_replay_sources(stage, config, libraries, record)
                module.write_text("import Mathlib\n")
                config.write_text('name = "changed"\n')
                with self.assertRaisesRegex(ValueError, "replay configuration or upstream pin changed"):
                    family.verify_replay_sources(stage, config, libraries, record)

    def test_longer_terminal_names_do_not_count_as_their_prefix(self):
        names = ["Demo.terminal", "Demo.terminal_isotypic", "Demo.terminal_retained"]
        lines = ["info: PAPER_CHECKED_CLOSURE " + name for name in names]
        check_closure_markers("\n".join(lines), names)
        for malformed in [lines[1:], lines + lines[:1], lines + ["PAPER_CHECKED_CLOSURE Demo.unexpected"]]:
            with self.assertRaises(ValueError):
                check_closure_markers("\n".join(malformed), names)

    def test_all_paper_type_probes_generate_qualified_constants(self):
        for frozen in [*FROZEN.values(), *(configuration(group)[1] for group in GROUPS)]:
            probe = exact_type_probe(frozen)
            self.assertEqual(probe.count(MARKER), len(frozen))
            for alias, root, *_ in frozen:
                self.assertIn(f"example : Step4PaperExpected.{alias} := @{root}", probe)

    def test_native_analytic_roots_replay_the_staged_dependencies_once(self):
        target = "Zeta23Arithmetic.Research.Step4Compression.Continuation.Example"
        root = "Zeta23.ThmE.LocalCountChi"
        common = "Zeta23.ThmE.LGrowth"
        retained = "Zeta23Arithmetic.New.Endgame.PrimeError"
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            (stage / "lakefile.toml").write_text("")
            for name, imports in ((target, [retained, root]), (root, [common, common]), (common, [])):
                path = stage / (name.replace(".", "/") + ".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("".join(f"import {module}\n" for module in imports))
            with patch("s3_execution.run") as run, patch("s3_execution.direct_elaboration_profile",
                    return_value={"package": [], "arithmetic": []}):
                build_module(stage, stage, target)
            self.assertEqual([c.args[2] for c in run.call_args_list],
                             ["retained-" + retained, "module-" + common, "module-" + root, "module-" + target])
            self.assertEqual(run.call_args_list[1].args[3][:3], ["lake", "env", "lean"])

    def test_long_batches_the_exact_retained_cone_and_preserves_direct_commands(self):
        import qualify_paper as paper

        target, = paper.MODULES["long"]
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            compact = Path(__file__).parent / "s4q-review-20261209/evidence/source-stage/lakefile.toml"
            (stage / "lakefile.toml").write_bytes(compact.read_bytes())
            for root in ("Zeta23", "Zeta23Arithmetic"):
                (stage / root).symlink_to(paper.REPO / root, target_is_directory=True)
            with patch("s3_execution.run") as original:
                build_module(stage, stage, target)
            commands = [call.args[3] for call in original.call_args_list]
            retained = [cmd[2] for cmd in commands if cmd[:2] == ["lake", "build"]]
            direct = [cmd for cmd in commands if cmd[:3] == ["lake", "env", "lean"]]
            self.assertIn("Zeta23Arithmetic.New.Filling.FillingTheorem", retained)
            self.assertIn("Zeta23Arithmetic.New.Endgame.LongForms", retained)
            self.assertEqual(len(commands), len(retained) + len(direct))
            with patch("qualify_paper.run") as missing:
                with self.assertRaisesRegex(ValueError, "missing Lake object"):
                    paper.build_long(stage, stage, target)
                self.assertEqual(missing.call_count, 1)

            def record_object(_stage, _out, name, command):
                paths = ([stage / ".lake/build/lib/lean" / paper.source(m).with_suffix(".olean")
                          for m in command[2:]] if name == "retained-long" else [Path(command[-2])])
                for path in paths:
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.touch()

            with patch("qualify_paper.run", side_effect=record_object) as batched:
                paper.build_long(stage, stage, target)
            self.assertEqual([call.args[3] for call in batched.call_args_list],
                             [["lake", "build", *retained], *direct])

    def test_long_preserves_archived_dependencies_and_rejects_cycles(self):
        import qualify_paper as paper

        target = paper.CONT + "Example"
        archive, dep = "Zeta23.ThmE.LocalCountChi", "Zeta23.ThmE.LGrowth"
        retained = "Zeta23Arithmetic.New.Endgame.PrimeError"
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            for name, imports in ((target, [retained, archive]), (archive, [dep, dep]), (dep, [])):
                path = stage / paper.source(name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("".join(f"public import {module}\n" for module in imports))
            self.assertEqual(paper.long_build_plan(stage, target), ([retained], [dep, archive, target]))
            (stage / paper.source(dep)).write_text("private import " + target + "\n")
            with self.assertRaisesRegex(ValueError, "cyclic paper import"):
                paper.long_build_plan(stage, target)

    def test_selected_index_guard_names_match_historical_declarations(self):
        # The proof traversal compares exact Lean names. A typo in an exclusion
        # would silently admit the retained proof even with a passing run.
        retained = {
            "Data.short_forms": "Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean",
            "Data.exists_family_covolumeSq_le": "Zeta23Arithmetic/New/Endgame/LongForms.lean",
            "Data.exists_indexDvd_Bmu_divisible": "Zeta23Arithmetic/New/Columns/LocalStatement.lean",
            "Data.IsMarked.hasType_prod_markOperator_pow": "Zeta23Arithmetic/New/Columns/LocalStatement.lean",
            "Data.m24_short_normalization_attributed":
                "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean",
        }
        exclusions = {root: set(blocked) for root, _, blocked in configuration("covolume")[2]}
        for root, source in retained.items():
            body = git("show", f"{BASE}:{source}").decode()
            self.assertRegex(body, rf"(?m)^(?:lemma|theorem) {re.escape(root)}\b")
            self.assertIn(root, exclusions["Data.m48_clear_projected_row"])
            self.assertIn(root, exclusions["Data.m48_projected_index_of_tested_exponents"])

    def test_roots_and_frozen_source_modules(self):
        seen = set()
        for group in GROUPS:
            modules, endpoints, cuts = configuration(group)
            roots = {root for names in modules.values() for root in names}
            self.assertTrue(seen.isdisjoint(roots), group)
            seen.update(roots)
            self.assertEqual(len(endpoints), len({alias for alias, *_ in endpoints}))
            self.assertTrue({root for _, root, _, _ in endpoints} <= roots)
            self.assertTrue({root for root, _, _ in cuts} <= roots)
            for module, names in modules.items():
                source = git("show", "HEAD:" + module.replace(".", "/") + ".lean").decode()
                for name in names:
                    short = re.escape(name.rsplit(".", 1)[-1])
                    self.assertRegex(source, rf"(?m)^(?:theorem|lemma)\s+(?:[\w']+\.)*{short}\b", name)
            for _, _, _, references in endpoints:
                for module in references:
                    path = module.replace(".", "/") + ".lean"
                    self.assertEqual(git("show", f"{BASE}:{path}"), git("show", f"HEAD:{path}"), path)
        self.assertTrue(set(HYBRID.values()) <= seen)


if __name__ == "__main__":
    unittest.main()

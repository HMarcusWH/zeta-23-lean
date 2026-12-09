"""Fast source and diagnostic checks for the Step 4 assembly matrix."""
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from qualify_assembly import BASE, GROUPS, HYBRID, configuration
from qualify_paper import FROZEN, check_closure_markers, exact_type_probe
from intake_successor import MARKER
from s3_direct import build_module, git


class AssemblyChecks(unittest.TestCase):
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
            with patch("s3_direct.run") as run, patch("s3_direct.direct_elaboration_profile",
                    return_value={"package": [], "arithmetic": []}):
                build_module(stage, stage, target)
            self.assertEqual([c.args[2] for c in run.call_args_list],
                             ["retained-" + retained, "module-" + common, "module-" + root, "module-" + target])
            self.assertEqual(run.call_args_list[1].args[3][:3], ["lake", "env", "lean"])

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

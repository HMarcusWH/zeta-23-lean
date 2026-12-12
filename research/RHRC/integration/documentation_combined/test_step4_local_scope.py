"""Exercise the narrow source inventory and reject unauthenticated changes."""

from hashlib import sha256
import json
import re
import unittest

if __package__:
    from . import step4_local_scope as scope
else:
    import step4_local_scope as scope


DOC = scope.PAYLOAD + "proof.md"
TOOL = scope.PAYLOAD + "checks/run.cpp"
OLD = "Zeta23/Example.lean"
PRODUCT = "research/RHRC/graph/generated/sample.json"
SHARD = "research/RHRC/graph/compiler/registered_dependencies/shard.jsonl"


SPECTRAL_NAMES = (
    "README.md",
    "jet/Orders.md",
    "jet/replay.py",
    "matrix/Index.md",
    "matrix/check_index.py",
    "boot/Barrier.md",
    "cayley/Pivot.md",
    "cayley/checks.mjs",
    "cayley/enclosures.py",
    "sign/Events.md",
    "sign/checks.py",
)


DUAL_NAMES = (
    "README.md",
    "Scalar.md",
    "Transfer.md",
    "analytic/Analysis.md",
    "audit/Audit.md",
    "audit/check_quartets.py",
    "audit/checked.txt",
    "cone.py",
    "contour/Contour.md",
    "contour/sample.py",
    "contour/samples.txt",
    "contour/upper.py",
    "contour/upper.txt",
    "mesh/Mesh.md",
    "mesh/oracle.py",
    "mesh/records/hidden.json",
    "mesh/records/results.csv",
    "mesh/records/summary.json",
    "mesh/replay.mjs",
    "mesh/run.py",
    "mesh/source.py",
    "operator/Native.md",
    "replay.sh",
    "source/Source.md",
    "source/source.py",
    "source/source.txt",
)
EXPECT_SCALAR_DUAL = True


DESCENT_NAMES = (
    "README.md",
    "average/Average.md",
    "average/interpolate.py",
    "average/record.json",
    "filter/Filter.md",
    "filter/Slopes.md",
    "filter/records/intervals.json",
    "filter/results.txt",
    "filter/test.py",
    "moments/Moments.md",
    "moments/moments.py",
    "moments/moments.txt",
    "multi/History.md",
    "multi/records/bounds.json",
    "multi/records/summary.json",
    "multi/replay.mjs",
    "multi/replay.py",
    "multi/results.txt",
    "native.py",
    "native.txt",
    "replay.sh",
    "scattering/Scattering.md",
    "scattering/checks.py",
    "scattering/checks.txt",
    "tilt/Descent.md",
    "tilt/Theta.md",
    "xi/Xi.md",
    "xi/fixed.json",
    "xi/replay.py",
    "xi/replay.txt",
    "xi/xi.json",
    "xi/xi.py",
)


class LocalSuccessorTest(unittest.TestCase):
    def setUp(self):
        graph = {"classes": ["RESEARCH_EXECUTABLE", "DOCUMENTATION", "REGISTRY",
                             "LEAN_SOURCE", "RESEARCH_FIXTURE"], "rules": []}
        semantics = {"standalone_module_roles": {"Original": "prior"},
                     "reachable_module_roles": {"Imported": "old"}}
        self.base = {
            scope.SEMANTICS: scope.encode(semantics),
            scope.GRAPH: json.dumps(graph, indent=2).encode() + b"\n",
            scope.DISPATCHER: b'    r3_anchor = "fcb5e2c969438028371679b9f441eeba872383f3"\n',
            OLD: b"old proof", PRODUCT: b"old product", SHARD: b"old frozen shard",
        }
        added = {DOC: b"note", TOOL: b"check", scope.TEST: b"test", scope.LEAN: b"candidate",
                 scope.SELF: scope.pin(scope.UNSEALED), scope.POLICY: b""}
        self.classes = scope.file_classes(added)
        self.files = {**self.base, **added}
        self.files[scope.SEMANTICS] = scope.semantics_postimage(self.base[scope.SEMANTICS])
        self.files[scope.DISPATCHER] = scope.dispatcher_postimage(self.base[scope.DISPATCHER])
        self.files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], self.classes)
        edits = {p: (scope.row(self.base[p]), scope.row(self.files[p]))
                 for p in scope.EDITS}
        self.files[scope.POLICY] = scope.manifest(self.rows(added), edits, added[scope.SELF])
        self.digest = sha256(self.files[scope.POLICY]).hexdigest()
        self.files[scope.SELF] = scope.pin(self.digest)

    @staticmethod
    def rows(files):
        return {p: scope.row(data) for p, data in files.items()}

    def check(self, files, *, modes=None, mutable=(), digest=None):
        rows = self.rows(files)
        for path, mode in (modes or {}).items():
            rows[path] = (mode, *rows[path][1:])
        return scope.verify_delta(self.rows(self.base), rows, set(mutable), self.base.__getitem__,
                                  files.__getitem__, digest or self.digest)

    def test_exact_delta_and_restricted_products(self):
        self.assertEqual(self.check(self.files), set(self.classes))
        changed = {**self.files, PRODUCT: b"regenerated"}
        self.check(changed, mutable={PRODUCT})
        with self.assertRaises(ValueError):
            self.check(changed)
        with self.assertRaises(ValueError):
            self.check({**self.files, SHARD: b"bad"}, mutable={PRODUCT})

    def test_every_source_edit_or_deletion_is_rejected(self):
        for path in self.files:
            with self.subTest(path=path):
                with self.assertRaises(ValueError):
                    self.check({**self.files, path: self.files[path] + b"\n"})
                without = dict(self.files)
                del without[path]
                with self.assertRaises(ValueError):
                    self.check(without)

    def test_unregistered_paths_and_file_modes(self):
        for path in (scope.PAYLOAD + "extra.md", scope.PAYLOAD + "escape.lean",
                     scope.PAYLOAD + "../alias.py", ".github/workflows/test.yml"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check({**self.files, path: b"extra"})
        for mode in ("120000", "100755", "160000"):
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                self.check(self.files, modes={DOC: mode})

    def test_seal_and_template(self):
        with self.assertRaises(ValueError):
            self.check(self.files, digest=scope.UNSEALED)
        with self.assertRaises(ValueError):
            self.check({**self.files, scope.SELF: self.files[scope.SELF] * 2})
        with self.assertRaises(ValueError):
            self.check({**self.files, scope.SELF: scope.pin(scope.UNSEALED)})

    def test_literal_graph_trust(self):
        rules = json.loads(self.files[scope.GRAPH])["rules"]
        for path, kind in self.classes.items():
            hits = [rule for rule in rules if re.search(rule["pattern"], path)]
            expected = "AUXILIARY_FORMALIZATION" if path == scope.LEAN else "AUDIT_ONLY"
            self.assertEqual([(r["trust_zone"], r["file_class"]) for r in hits], [(expected, kind)])
        self.assertFalse(any(re.search(r["pattern"], DOC + ".lean") for r in rules))


    def test_exact_support_module_and_role(self):
        module = "Zeta23.Step4Compression.Native.LocalScale"
        role = "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
        self.assertEqual(scope.LEAN, "Zeta23/Step4Compression/Native/LocalScale.lean")
        self.assertEqual([p for p, k in self.classes.items() if k == "LEAN_SOURCE"], [scope.LEAN])
        self.assertEqual(json.loads(self.files[scope.POLICY])["standalone_module_roles"], {module: role})
        expected = json.loads(self.base[scope.SEMANTICS])
        expected["standalone_module_roles"][module] = role
        self.assertEqual(json.loads(self.files[scope.SEMANTICS]), expected)
        for group in ("standalone_module_roles", "reachable_module_roles"):
            old = json.loads(self.base[scope.SEMANTICS])
            old[group][module] = "prior"
            with self.assertRaises(ValueError):
                scope.semantics_postimage(scope.encode(old))
        for mode in ("100755", "120000", "160000"):
            with self.assertRaises(ValueError):
                self.check(self.files, modes={scope.LEAN: mode})

    def test_reject_other_modules_or_role_changes(self):
        other = scope.LEAN.replace("LocalScale", "Other")
        with self.assertRaises(ValueError):
            scope.file_classes(set(self.classes) - {scope.LEAN})
        with self.assertRaises(ValueError):
            scope.file_classes((set(self.classes) - {scope.LEAN}) | {other})
        with self.assertRaises(ValueError):
            scope.file_classes(set(self.classes) | {other})
        with self.assertRaises(ValueError):
            scope.graph_postimage(self.base[scope.GRAPH], {**self.classes, DOC: "LEAN_SOURCE"})
        changed = json.loads(self.files[scope.SEMANTICS])
        changed["standalone_module_roles"][scope.MODULE] = "PROMOTED"
        with self.assertRaisesRegex(ValueError, "semantic role"):
            self.check({**self.files, scope.SEMANTICS: scope.encode(changed)})
        with self.assertRaises(ValueError):
            self.check(self.files, mutable={scope.SEMANTICS})


    def test_exact_moving_research_delta(self):
        old = {k: "before" for k in scope.MOVING_EDITS | {scope.LEAN, OLD, DOC}}
        new = {**old, **{k: "after" for k in scope.MOVING_ADDED | scope.MOVING_EDITS}}
        scope.check_moving_delta(old, new)
        self.assertEqual(len(scope.MOVING_ADDED), 5)
        self.assertEqual(len(scope.MOVING_EDITS), 7)
        for k in (scope.LEAN, OLD, DOC, TOOL, scope.SEMANTICS, scope.DISPATCHER):
            with self.assertRaises(ValueError):
                scope.check_moving_delta(old, {**new, k: "different"})
        for k in new:
            with self.assertRaises(ValueError):
                scope.check_moving_delta(old, {p: v for p, v in new.items() if p != k})
        for k in scope.MOVING_EDITS:
            with self.assertRaises(ValueError):
                scope.check_moving_delta(old, {**new, k: "before"})


    def test_exact_transfer_research_delta(self):
        expected = {scope.PAYLOAD + "transfer/" + name for name in (
            "Bridge.md", "Leakage.md", "Matrix.md", "Radical.md",
            "verify_bridge.py", "leakage_checks.py",
        )}
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST, scope.PAYLOAD + "README.md",
                 scope.PAYLOAD + "SHA256SUMS", scope.PAYLOAD + "check.py"}
        self.assertEqual(scope.TRANSFER_ADDED, expected)
        self.assertEqual(scope.TRANSFER_EDITS, edits)
        self.assertEqual(scope.TRANSFER_EDITS, scope.MOVING_EDITS)
        kept = scope.MOVING_ADDED | {scope.LEAN, OLD, DOC, scope.SEMANTICS, scope.DISPATCHER, PRODUCT}
        second = {path: "before" for path in edits | kept}
        third = {**second, **{path: "after" for path in expected | edits}}
        scope.check_transfer_delta(second, third)
        for k in kept | {TOOL, scope.PAYLOAD + "transfer/Extra.md", "Zeta23/Unexpected.lean"}:
            with self.subTest(path=k), self.assertRaises(ValueError):
                scope.check_transfer_delta(second, {**third, k: "different"})
        for k in third:
            with self.subTest(missing=k), self.assertRaises(ValueError):
                scope.check_transfer_delta(second, {p: v for p, v in third.items() if p != k})
        for k in edits:
            with self.subTest(unchanged=k), self.assertRaises(ValueError):
                scope.check_transfer_delta(second, {**third, k: second[k]})

    def test_transfer_seal_binds_files_and_predecessor(self):
        self.assertEqual(scope.SECOND, "80c96ca966840a52b69e89ea35f5ffe238b97a6a")
        self.assertEqual(scope.SECOND_TREE, "4fd88c0db91c803d99d3410a14ad9520032d8ba1")
        self.assertEqual(scope.SECOND_POLICY,
                         "8e47beb838d972db116db49ff146f2ed91091c392527830fe66c0c177cb85a06")
        files = {**self.files, **{k: k.encode() for k in scope.TRANSFER_ADDED}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        for wrong in (scope.FIRST_POLICY, scope.SECOND_POLICY):
            with self.assertRaises(ValueError):
                self.check(files, digest=wrong)
        for k in scope.TRANSFER_ADDED:
            self.assertEqual(classes[k], "DOCUMENTATION" if k.endswith(".md") else "RESEARCH_EXECUTABLE")
            with self.subTest(changed=k), self.assertRaises(ValueError):
                self.check({**files, k: b"different"}, digest=digest)
            with self.subTest(mode=k), self.assertRaises(ValueError):
                self.check(files, modes={k: "100755"}, digest=digest)


    def test_exact_block_research_delta(self):
        self.assertEqual(scope.THIRD, "7f18f7cb4066a1837740f3c6b7491fbd575ca9a0")
        self.assertEqual(scope.THIRD_TREE, "f7400fd54c4571f7aa80ac6c8f018e9606487846")
        self.assertEqual(scope.THIRD_POLICY,
                         "df1af4269743450f80b78d1bbe9f01be2361749a21699c409a6139635c746b6a")
        expected = {scope.PAYLOAD + "blocks/" + name for name in (
            "Blocks.tex", "Uniform.md", "cutoff.md", "literature.md", "matrix.md",
            "theta.md", "ramp.md", "Szego.md", "Dual.md", "checks.py",
        )}
        lean = "Zeta23/Step4Compression/Native/ReciprocalBlocks.lean"
        self.assertEqual(scope.BLOCK_LEAN, lean)
        expected.add(lean)
        edits = {scope.GRAPH, scope.SEMANTICS, scope.POLICY, scope.SELF, scope.TEST,
                 scope.PAYLOAD + "README.md", scope.PAYLOAD + "SHA256SUMS", scope.PAYLOAD + "check.py"}
        self.assertEqual(scope.BLOCK_ADDED, expected)
        self.assertEqual(scope.BLOCK_EDITS, edits)
        kept = scope.MOVING_ADDED | scope.TRANSFER_ADDED | {scope.LEAN, OLD, DOC, scope.DISPATCHER, PRODUCT}
        third = {p: "before" for p in edits | kept}
        fourth = {**third, **{p: "after" for p in expected | edits}}
        scope.check_block_delta(third, fourth)
        for p in kept | {TOOL, scope.PAYLOAD + "blocks/Extra.md", "Zeta23/Unexpected.lean"}:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_block_delta(third, {**fourth, p: "different"})
        for p in fourth:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_block_delta(third, {k: v for k, v in fourth.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_block_delta(third, {**fourth, p: third[p]})

    def test_block_support_roles_and_graph(self):
        roles = {"Zeta23.Step4Compression.Native." + name: "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
                 for name in ("LocalScale", "ReciprocalBlocks")}
        expected = json.loads(self.base[scope.SEMANTICS])
        expected["standalone_module_roles"].update(roles)
        post = scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True)
        self.assertEqual(json.loads(post), expected)
        for group in ("standalone_module_roles", "reachable_module_roles"):
            for name in roles:
                old = json.loads(self.base[scope.SEMANTICS])
                old[group][name] = "prior"
                with self.subTest(group=group, module=name), self.assertRaises(ValueError):
                    scope.semantics_postimage(scope.encode(old), with_blocks=True)
        added = self.classes.keys() | scope.BLOCK_ADDED
        classes = scope.file_classes(added)
        graph = json.loads(scope.graph_postimage(self.base[scope.GRAPH], classes))
        for path in added:
            hits = [rule for rule in graph["rules"] if re.search(rule["pattern"], path)]
            trust = "AUXILIARY_FORMALIZATION" if path in (scope.LEAN, scope.BLOCK_LEAN) else "AUDIT_ONLY"
            self.assertEqual([(r["trust_zone"], r["file_class"]) for r in hits], [(trust, classes[path])])
        self.assertEqual({p for p, k in classes.items() if k == "LEAN_SOURCE"},
                         {scope.LEAN, scope.BLOCK_LEAN})
        for path in scope.BLOCK_FILES:
            self.assertEqual(classes[path],
                             "RESEARCH_EXECUTABLE" if path.endswith(".py") else "DOCUMENTATION")
        for path in scope.BLOCK_ADDED | {scope.LEAN}:
            with self.subTest(missing=path), self.assertRaises(ValueError):
                scope.file_classes(added - {path})
        for path in (scope.PAYLOAD + "blocks/other.md", scope.BLOCK_LEAN.replace("Blocks", "Block")):
            with self.subTest(extra=path), self.assertRaises(ValueError):
                scope.file_classes(added | {path})

    def test_block_seal_binds_both_modules_and_standalone_roles(self):
        files = {**self.files, **{p: p.encode() for p in scope.BLOCK_ADDED}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        policy = json.loads(files[scope.POLICY])
        self.assertEqual(policy["standalone_module_roles"],
                         {scope.MODULE: scope.ROLE, scope.BLOCK_MODULE: scope.ROLE})
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        for predecessor in (scope.FIRST_POLICY, scope.SECOND_POLICY, scope.THIRD_POLICY):
            with self.subTest(old=predecessor), self.assertRaises(ValueError):
                self.check(files, digest=predecessor)
        for path in scope.BLOCK_ADDED | {scope.LEAN}:
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)
        for name in (scope.MODULE, scope.BLOCK_MODULE):
            changed = json.loads(files[scope.SEMANTICS])
            changed["standalone_module_roles"][name] = "PROMOTED"
            with self.subTest(role=name), self.assertRaisesRegex(ValueError, "semantic role"):
                self.check({**files, scope.SEMANTICS: scope.encode(changed)}, digest=digest)


    def test_exact_origin_research_delta(self):
        self.assertEqual(scope.FOURTH, "35137e965b8f463304a1c39f150bc6beeb76ab4a")
        self.assertEqual(scope.FOURTH_TREE, "4bf9446cb1cb924c2c7a5fc2b766db6e55b2fd4f")
        self.assertEqual(scope.FOURTH_POLICY,
                         "aff9867d494ca9bd60667adefc50c37faa89fc8ddc61db0f8f602da9af27d259")
        expected = {scope.PAYLOAD + "origin/" + name for name in (
            "Integer.md", "entropy.md", "endpoint.md", "replace.md", "Band.md", "checks.py", "lattice.md",
        )}
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST, scope.PAYLOAD + "README.md",
                 scope.PAYLOAD + "SHA256SUMS", scope.PAYLOAD + "check.py"}
        self.assertEqual(scope.ORIGIN_ADDED, expected)
        self.assertEqual(scope.ORIGIN_EDITS, edits)
        kept = scope.MOVING_ADDED | scope.TRANSFER_ADDED | scope.BLOCK_ADDED | {
            scope.LEAN, OLD, DOC, scope.SEMANTICS, scope.DISPATCHER, PRODUCT,
        }
        fourth = {p: "before" for p in edits | kept}
        fifth = {**fourth, **{p: "after" for p in expected | edits}}
        scope.check_origin_delta(fourth, fifth)
        for p in kept | {TOOL, scope.PAYLOAD + "origin/Other.md", "Zeta23/Unexpected.lean"}:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_origin_delta(fourth, {**fifth, p: "different"})
        for p in fifth:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_origin_delta(fourth, {k: v for k, v in fifth.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_origin_delta(fourth, {**fifth, p: fourth[p]})

    def test_origin_seal_and_audit_only_classification(self):
        files = {**self.files, **{p: p.encode() for p in scope.BLOCK_ADDED | scope.ORIGIN_ADDED}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        rules = json.loads(files[scope.GRAPH])["rules"]
        policy = json.loads(files[scope.POLICY])
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        self.assertEqual(policy["standalone_module_roles"],
                         {scope.MODULE: scope.ROLE, scope.BLOCK_MODULE: scope.ROLE})
        with self.assertRaises(ValueError):
            self.check(files, digest=scope.FOURTH_POLICY)
        for path in scope.ORIGIN_ADDED:
            matches = [(r["file_class"], r["trust_zone"]) for r in rules if re.search(r["pattern"], path)]
            kind = "RESEARCH_EXECUTABLE" if path.endswith(".py") else "DOCUMENTATION"
            self.assertEqual(matches, [(kind, "AUDIT_ONLY")])
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)


    def test_exact_encabulator_delta_and_frozen_runner(self):
        self.assertEqual(scope.FIFTH, "5dc6dad4bce4b1fe1da777c2675132d31b324e95")
        self.assertEqual(scope.FIFTH_TREE, "55e14bf97ed8ecb88f8fc1c18505185664c19d2c")
        self.assertEqual(scope.FIFTH_POLICY,
                         "4ab3762ca1fdcfdd067140728b55bfd2c7a9b0d5aeed354b514a3ccc951f2b9c")
        prefix = scope.PAYLOAD + "encabulator/"
        additions = {prefix + name for name in (
            "README.md", "filter/Filter.md", "filter/run.py", "products/Products.md",
            "products/checks.mjs", "ramp/Oscillation.md", "ramp/checks.py",
            "weil/Stencil.md", "weil/verify_stencil.py",
        )}
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST, scope.PAYLOAD + "README.md",
                 scope.PAYLOAD + "SHA256SUMS"}
        self.assertEqual(scope.ENCABULATOR_ADDED, additions)
        self.assertEqual(scope.ENCABULATOR_EDITS, edits)
        kept = scope.MOVING_ADDED | scope.TRANSFER_ADDED | scope.BLOCK_ADDED | scope.ORIGIN_ADDED | {
            scope.PAYLOAD + "check.py", scope.LEAN, OLD, DOC, scope.SEMANTICS, scope.DISPATCHER, PRODUCT,
        }
        fifth = {p: "before" for p in edits | kept}
        sixth = {**fifth, **{p: "after" for p in additions | edits}}
        scope.check_encabulator_delta(fifth, sixth)
        for p in kept | {TOOL, prefix + "ramp/results.json", "Zeta23/Unexpected.lean"}:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_encabulator_delta(fifth, {**sixth, p: "different"})
        for p in sixth:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_encabulator_delta(fifth, {k: v for k, v in sixth.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_encabulator_delta(fifth, {**sixth, p: fifth[p]})

    def test_encabulator_seal_and_audit_only_classification(self):
        payload = scope.BLOCK_ADDED | scope.ORIGIN_ADDED | scope.ENCABULATOR_ADDED
        files = {**self.files, **{p: p.encode() for p in payload}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        rules = json.loads(files[scope.GRAPH])["rules"]
        policy = json.loads(files[scope.POLICY])
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        self.assertEqual(policy["standalone_module_roles"],
                         {scope.MODULE: scope.ROLE, scope.BLOCK_MODULE: scope.ROLE})
        with self.assertRaises(ValueError):
            self.check(files, digest=scope.FIFTH_POLICY)
        for path in scope.ENCABULATOR_ADDED:
            matches = [(r["file_class"], r["trust_zone"]) for r in rules if re.search(r["pattern"], path)]
            kind = "DOCUMENTATION" if path.endswith(".md") else "RESEARCH_EXECUTABLE"
            self.assertEqual(matches, [(kind, "AUDIT_ONLY")])
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)


    def test_exact_spectral_delta_and_frozen_runner(self):
        self.assertEqual(scope.SIXTH, "fbd709b59a68254afde03470072449ed5ec35063")
        self.assertEqual(scope.SIXTH_TREE, "e8ac7df41c9aa7ad817ab0a2d9a953973c22c46b")
        self.assertEqual(scope.SIXTH_POLICY,
                         "53cc2203c9eeed551fc98e795b6f6c6901a5064d2dcecbb1875b93daabed1365")
        prefix = scope.PAYLOAD + "spectral/"
        additions = {prefix + name for name in SPECTRAL_NAMES}
        self.assertEqual(len(additions), len(SPECTRAL_NAMES))
        self.assertEqual(scope.SPECTRAL_NAMES, SPECTRAL_NAMES)
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST, scope.PAYLOAD + "README.md",
                 scope.PAYLOAD + "SHA256SUMS"}
        self.assertEqual(scope.SPECTRAL_ADDED, additions)
        self.assertEqual(scope.SPECTRAL_EDITS, edits)
        kept = (scope.MOVING_ADDED | scope.TRANSFER_ADDED | scope.BLOCK_ADDED | scope.ORIGIN_ADDED
                | scope.ENCABULATOR_ADDED | {scope.PAYLOAD + "check.py", scope.LEAN, OLD, DOC,
                                            scope.SEMANTICS, scope.DISPATCHER, PRODUCT, SHARD})
        sixth = {p: "before" for p in edits | kept}
        seventh = {**sixth, **{p: "after" for p in additions | edits}}
        scope.check_spectral_delta(sixth, seventh)
        for p in kept | {TOOL, prefix + "jet/unreviewed.md", "Zeta23/Unexpected.lean"}:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_spectral_delta(sixth, {**seventh, p: "different"})
        for p in seventh:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_spectral_delta(sixth, {k: v for k, v in seventh.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_spectral_delta(sixth, {**seventh, p: sixth[p]})

    def test_spectral_seal_and_audit_only_classification(self):
        payload = scope.BLOCK_ADDED | scope.ORIGIN_ADDED | scope.ENCABULATOR_ADDED | scope.SPECTRAL_ADDED
        files = {**self.files, **{p: p.encode() for p in payload}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        rules = json.loads(files[scope.GRAPH])["rules"]
        policy = json.loads(files[scope.POLICY])
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        self.assertEqual(policy["standalone_module_roles"],
                         {scope.MODULE: scope.ROLE, scope.BLOCK_MODULE: scope.ROLE})
        for wrong in (scope.FIRST_POLICY, scope.SECOND_POLICY, scope.THIRD_POLICY,
                      scope.FOURTH_POLICY, scope.FIFTH_POLICY, scope.SIXTH_POLICY):
            with self.subTest(predecessor=wrong), self.assertRaises(ValueError):
                self.check(files, digest=wrong)
        for path in scope.SPECTRAL_ADDED:
            matches = [(r["file_class"], r["trust_zone"]) for r in rules if re.search(r["pattern"], path)]
            if path.endswith((".md", ".tex", ".txt")):
                kind = "DOCUMENTATION"
            elif path.endswith((".json", ".csv", "/SHA256SUMS")):
                kind = "RESEARCH_FIXTURE"
            else:
                kind = "RESEARCH_EXECUTABLE"
            self.assertEqual(matches, [(kind, "AUDIT_ONLY")])
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)


    def test_exact_strict_delta_and_frozen_spectral_sources(self):
        self.assertEqual(scope.SEVENTH, "5774053f87531ae3a71701164fbbfeafbb82bce5")
        self.assertEqual(scope.SEVENTH_TREE, "b4969158f4ea561fa6fa202064cf39cbb11e243b")
        self.assertEqual(scope.SEVENTH_POLICY,
                         "beaa6c4749db507278159cac4a7397cc82f6a51de02a7a5e1c17134e417950fb")
        prefix = scope.PAYLOAD + "spectral/jet/"
        additions = {prefix + "Strict.md", prefix + "strict.py"}
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST, scope.PAYLOAD + "README.md",
                 scope.PAYLOAD + "SHA256SUMS"}
        self.assertEqual(scope.STRICT_ADDED, additions)
        self.assertEqual(scope.STRICT_EDITS, edits)
        kept = (scope.MOVING_ADDED | scope.TRANSFER_ADDED | scope.BLOCK_ADDED | scope.ORIGIN_ADDED
                | scope.ENCABULATOR_ADDED | scope.SPECTRAL_ADDED
                | {scope.PAYLOAD + "check.py", scope.LEAN, OLD, DOC, scope.SEMANTICS,
                   scope.DISPATCHER, PRODUCT, SHARD})
        seventh = {p: "before" for p in edits | kept}
        eighth = {**seventh, **{p: "after" for p in additions | edits}}
        scope.check_strict_delta(seventh, eighth)
        for p in kept | {TOOL, prefix + "strict.md", prefix + "extra.py", "Zeta23/Unexpected.lean"}:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_strict_delta(seventh, {**eighth, p: "different"})
        for p in eighth:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_strict_delta(seventh, {k: v for k, v in eighth.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_strict_delta(seventh, {**eighth, p: seventh[p]})

    def test_strict_seal_and_audit_only_classification(self):
        payload = (scope.BLOCK_ADDED | scope.ORIGIN_ADDED | scope.ENCABULATOR_ADDED
                   | scope.SPECTRAL_ADDED | scope.STRICT_ADDED)
        files = {**self.files, **{p: p.encode() for p in payload}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        rules = json.loads(files[scope.GRAPH])["rules"]
        policy = json.loads(files[scope.POLICY])
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        self.assertEqual(policy["standalone_module_roles"],
                         {scope.MODULE: scope.ROLE, scope.BLOCK_MODULE: scope.ROLE})
        for wrong in (scope.FIRST_POLICY, scope.SECOND_POLICY, scope.THIRD_POLICY,
                      scope.FOURTH_POLICY, scope.FIFTH_POLICY, scope.SIXTH_POLICY, scope.SEVENTH_POLICY):
            with self.subTest(predecessor=wrong), self.assertRaises(ValueError):
                self.check(files, digest=wrong)
        for path in scope.STRICT_ADDED:
            matches = [(r["file_class"], r["trust_zone"]) for r in rules if re.search(r["pattern"], path)]
            kind = "DOCUMENTATION" if path.endswith(".md") else "RESEARCH_EXECUTABLE"
            self.assertEqual(matches, [(kind, "AUDIT_ONLY")])
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)


    def test_exact_dual_delta_and_frozen_strict_sources(self):
        self.assertEqual(scope.EIGHTH, "45fb1d66755958bf5b1eb91840dc40c7f8334e84")
        self.assertEqual(scope.EIGHTH_TREE, "3af96973b8333f2f5629da6eeab77fe289dfad9b")
        self.assertEqual(scope.EIGHTH_POLICY,
                         "2fb9927607663546cbe48c425b7f34f2f2e71d38bceea80dfc695b78fd4c6fce")
        prefix = scope.PAYLOAD + "dual/"
        lean = "Zeta23/Step4Compression/Native/ScalarDual.lean"
        self.assertEqual(scope.DUAL_LEAN, lean)
        self.assertEqual(scope.DUAL_NAMES, DUAL_NAMES)
        additions = {prefix + name for name in DUAL_NAMES}
        self.assertEqual(len(additions), len(DUAL_NAMES))
        self.assertEqual(scope.DUAL_FILES, additions)
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST,
                 scope.PAYLOAD + "README.md", scope.PAYLOAD + "SHA256SUMS"}
        kept = (scope.MOVING_ADDED | scope.TRANSFER_ADDED | scope.BLOCK_ADDED | scope.ORIGIN_ADDED
                | scope.ENCABULATOR_ADDED | scope.SPECTRAL_ADDED | scope.STRICT_ADDED
                | {scope.PAYLOAD + "check.py", scope.LEAN, OLD, DOC, scope.DISPATCHER, PRODUCT, SHARD})
        if EXPECT_SCALAR_DUAL:
            additions.add(lean)
            edits.add(scope.SEMANTICS)
        else:
            kept = kept | {scope.SEMANTICS}
        self.assertEqual(scope.DUAL_ADDED, additions)
        self.assertEqual(scope.DUAL_EDITS, edits)
        eighth = {p: "before" for p in edits | kept}
        ninth = {**eighth, **{p: "after" for p in additions | edits}}
        scope.check_dual_delta(eighth, ninth)
        other = {TOOL, prefix + "unreviewed.md", prefix + "README.MD", "Zeta23/Unexpected.lean"}
        if not EXPECT_SCALAR_DUAL:
            other.add(lean)
        for p in kept | other:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_dual_delta(eighth, {**ninth, p: "different"})
        for p in ninth:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_dual_delta(eighth, {k: v for k, v in ninth.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_dual_delta(eighth, {**ninth, p: eighth[p]})

    def test_dual_seal_roles_and_graph(self):
        payload = (scope.BLOCK_ADDED | scope.ORIGIN_ADDED | scope.ENCABULATOR_ADDED
                   | scope.SPECTRAL_ADDED | scope.STRICT_ADDED | scope.DUAL_ADDED)
        files = {**self.files, **{p: p.encode() for p in payload}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(
            self.base[scope.SEMANTICS], with_blocks=True, with_dual=EXPECT_SCALAR_DUAL)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        rules = json.loads(files[scope.GRAPH])["rules"]
        policy = json.loads(files[scope.POLICY])
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        modules = ["LocalScale", "ReciprocalBlocks"]
        if EXPECT_SCALAR_DUAL:
            modules.append("ScalarDual")
        roles = {"Zeta23.Step4Compression.Native." + name: "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
                 for name in modules}
        expected = json.loads(self.base[scope.SEMANTICS])
        expected["standalone_module_roles"].update(roles)
        self.assertEqual(json.loads(files[scope.SEMANTICS]), expected)
        self.assertEqual(policy["standalone_module_roles"], roles)
        lean = {name.replace(".", "/") + ".lean" for name in roles}
        self.assertEqual({p for p, k in classes.items() if k == "LEAN_SOURCE"}, lean)
        for wrong in (scope.FIRST_POLICY, scope.SECOND_POLICY, scope.THIRD_POLICY,
                      scope.FOURTH_POLICY, scope.FIFTH_POLICY, scope.SIXTH_POLICY,
                      scope.SEVENTH_POLICY, scope.EIGHTH_POLICY):
            with self.subTest(predecessor=wrong), self.assertRaises(ValueError):
                self.check(files, digest=wrong)
        for path in scope.DUAL_ADDED | lean:
            matches = [(r["file_class"], r["trust_zone"]) for r in rules if re.search(r["pattern"], path)]
            if path in lean:
                self.assertEqual(matches, [("LEAN_SOURCE", "AUXILIARY_FORMALIZATION")])
            else:
                if path.endswith((".md", ".tex", ".txt")):
                    kind = "DOCUMENTATION"
                elif path.endswith((".json", ".csv", "/SHA256SUMS")):
                    kind = "RESEARCH_FIXTURE"
                else:
                    kind = "RESEARCH_EXECUTABLE"
                self.assertEqual(matches, [(kind, "AUDIT_ONLY")])
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)
        for group in ("standalone_module_roles", "reachable_module_roles"):
            for name in roles:
                old = json.loads(self.base[scope.SEMANTICS])
                old[group][name] = "prior"
                with self.subTest(group=group, module=name), self.assertRaises(ValueError):
                    scope.semantics_postimage(scope.encode(old), with_blocks=True, with_dual=EXPECT_SCALAR_DUAL)
                promoted = json.loads(files[scope.SEMANTICS])
                promoted[group][name] = "PROMOTED"
                with self.subTest(changed_group=group, module=name), self.assertRaisesRegex(ValueError, "semantic role"):
                    self.check({**files, scope.SEMANTICS: scope.encode(promoted)}, digest=digest)
        paths = set(added)
        for p in scope.DUAL_ADDED:
            with self.subTest(omitted=p), self.assertRaises(ValueError):
                scope.file_classes(paths - {p})
        with self.assertRaises(ValueError):
            scope.file_classes(paths | {scope.PAYLOAD + "dual/unreviewed.md"})
        with self.assertRaises(ValueError):
            scope.file_classes(paths ^ {scope.DUAL_LEAN})
        with self.assertRaises(ValueError):
            scope.semantics_postimage(self.base[scope.SEMANTICS], with_dual=True)
        if not EXPECT_SCALAR_DUAL:
            with self.assertRaises(ValueError):
                scope.semantics_postimage(self.base[scope.SEMANTICS], with_blocks=True, with_dual=True)


    def test_exact_descent_delta_and_frozen_dual_sources(self):
        self.assertEqual(scope.NINTH, "6a447779cdcfbeb2d7513f2f4e2993065aeb4244")
        self.assertEqual(scope.NINTH_TREE, "1d592bc82dec55c0855d8347b6f98a1942bee133")
        self.assertEqual(scope.NINTH_POLICY,
                         "da534b84419882682dd3f1c849b3714be693ce23ef3c93ff03c77488a9370162")
        self.assertIs(EXPECT_SCALAR_DUAL, True)
        self.assertIsInstance(DESCENT_NAMES, tuple)
        self.assertTrue(DESCENT_NAMES)
        self.assertEqual(scope.DESCENT_NAMES, DESCENT_NAMES)
        prefix = scope.PAYLOAD + "descent/"
        additions = {prefix + name for name in DESCENT_NAMES}
        self.assertEqual(len(additions), len(DESCENT_NAMES))
        self.assertEqual(scope.DESCENT_ADDED, additions)
        edits = {scope.GRAPH, scope.POLICY, scope.SELF, scope.TEST,
                 scope.PAYLOAD + "README.md", scope.PAYLOAD + "SHA256SUMS"}
        self.assertEqual(scope.DESCENT_EDITS, edits)
        kept = (scope.MOVING_ADDED | scope.TRANSFER_ADDED | scope.BLOCK_ADDED | scope.ORIGIN_ADDED
                | scope.ENCABULATOR_ADDED | scope.SPECTRAL_ADDED | scope.STRICT_ADDED
                | scope.DUAL_ADDED | {scope.PAYLOAD + "check.py", scope.LEAN, OLD, DOC,
                                     scope.DISPATCHER, scope.SEMANTICS, PRODUCT, SHARD})
        ninth = {p: "before" for p in edits | kept}
        tenth = {**ninth, **{p: "after" for p in additions | edits}}
        scope.check_descent_delta(ninth, tenth)
        other = {TOOL, prefix + "unreviewed.md", prefix + "escape.lean", "Zeta23/Unexpected.lean"}
        for p in kept | other:
            with self.subTest(path=p), self.assertRaises(ValueError):
                scope.check_descent_delta(ninth, {**tenth, p: "different"})
        for p in tenth:
            with self.subTest(missing=p), self.assertRaises(ValueError):
                scope.check_descent_delta(ninth, {k: v for k, v in tenth.items() if k != p})
        for p in edits:
            with self.subTest(unchanged=p), self.assertRaises(ValueError):
                scope.check_descent_delta(ninth, {**tenth, p: ninth[p]})

    def test_descent_seal_and_unchanged_lean_roles(self):
        payload = (scope.BLOCK_ADDED | scope.ORIGIN_ADDED | scope.ENCABULATOR_ADDED
                   | scope.SPECTRAL_ADDED | scope.STRICT_ADDED | scope.DUAL_ADDED
                   | scope.DESCENT_ADDED)
        files = {**self.files, **{p: p.encode() for p in payload}}
        added = {p: files[p] for p in files.keys() - self.base.keys()}
        classes = scope.file_classes(added)
        files[scope.GRAPH] = scope.graph_postimage(self.base[scope.GRAPH], classes)
        files[scope.SEMANTICS] = scope.semantics_postimage(
            self.base[scope.SEMANTICS], with_blocks=True, with_dual=True)
        edits = {p: (scope.row(self.base[p]), scope.row(files[p])) for p in scope.EDITS}
        files[scope.POLICY] = scope.manifest(self.rows(added), edits, scope.pin(scope.UNSEALED))
        digest = sha256(files[scope.POLICY]).hexdigest()
        files[scope.SELF] = scope.pin(digest)
        self.check(files, digest=digest)
        rules = json.loads(files[scope.GRAPH])["rules"]
        policy = json.loads(files[scope.POLICY])
        self.assertIs(policy["canonical_admission"], False)
        self.assertIs(policy["proof_acceptance"], False)
        roles = {"Zeta23.Step4Compression.Native." + name: "STEP4_UNQUALIFIED_SOURCE_CANDIDATE"
                 for name in ("LocalScale", "ReciprocalBlocks", "ScalarDual")}
        expected = json.loads(self.base[scope.SEMANTICS])
        expected["standalone_module_roles"].update(roles)
        self.assertEqual(json.loads(files[scope.SEMANTICS]), expected)
        self.assertEqual(policy["standalone_module_roles"], roles)
        lean = {name.replace(".", "/") + ".lean" for name in roles}
        self.assertEqual({p for p, k in classes.items() if k == "LEAN_SOURCE"}, lean)
        for wrong in (scope.FIRST_POLICY, scope.SECOND_POLICY, scope.THIRD_POLICY,
                      scope.FOURTH_POLICY, scope.FIFTH_POLICY, scope.SIXTH_POLICY,
                      scope.SEVENTH_POLICY, scope.EIGHTH_POLICY, scope.NINTH_POLICY):
            with self.subTest(predecessor=wrong), self.assertRaises(ValueError):
                self.check(files, digest=wrong)
        for path in scope.DESCENT_ADDED | lean:
            matches = [(r["file_class"], r["trust_zone"]) for r in rules if re.search(r["pattern"], path)]
            if path in lean:
                self.assertEqual(matches, [("LEAN_SOURCE", "AUXILIARY_FORMALIZATION")])
            else:
                if path.endswith((".md", ".tex", ".txt")):
                    kind = "DOCUMENTATION"
                elif path.endswith((".json", ".csv", "/SHA256SUMS")):
                    kind = "RESEARCH_FIXTURE"
                else:
                    self.assertTrue(path.endswith((".py", ".sh", ".js", ".mjs", ".cpp")))
                    kind = "RESEARCH_EXECUTABLE"
                self.assertEqual(matches, [(kind, "AUDIT_ONLY")])
            with self.subTest(changed=path), self.assertRaises(ValueError):
                self.check({**files, path: b"different"}, digest=digest)
            for mode in ("100755", "120000", "160000"):
                with self.subTest(mode=mode, path=path), self.assertRaises(ValueError):
                    self.check(files, modes={path: mode}, digest=digest)
        paths = set(added)
        for p in scope.DESCENT_ADDED | scope.DUAL_ADDED:
            with self.subTest(omitted=p), self.assertRaises(ValueError):
                self.check({k: v for k, v in files.items() if k != p}, digest=digest)
        for extra in ("descent/unreviewed.md", "descent/extra.lean", "dual/unreviewed.md"):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                scope.file_classes(paths | {scope.PAYLOAD + extra})
        with self.assertRaises(ValueError):
            scope.file_classes(paths - scope.DUAL_ADDED)
        with self.assertRaises(ValueError):
            self.check({**files, scope.SEMANTICS: self.base[scope.SEMANTICS]}, digest=digest)


if __name__ == "__main__":
    unittest.main()

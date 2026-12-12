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


class LocalSuccessorTest(unittest.TestCase):
    def setUp(self):
        graph = {"classes": ["RESEARCH_EXECUTABLE", "DOCUMENTATION", "REGISTRY", "LEAN_SOURCE"], "rules": []}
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


if __name__ == "__main__":
    unittest.main()

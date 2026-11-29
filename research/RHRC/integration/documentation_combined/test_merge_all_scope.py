"""Exercise fail-closed source-union and generated-product boundaries."""

import unittest

from . import merge_all_scope as scope

def row(digit="1", mode="100644"):
    return mode, "blob", digit * 40


class IntegratedScopeTests(unittest.TestCase):
    def setUp(self):
        self.frozen = set(scope.combined.historical.round6.FROZEN_PRODUCTS)
        self.active = scope.REGISTERED_SHARDS | {"generated/example.json"}
        self.old = {name: row() for name in scope.EDITED | self.frozen | self.active}
        self.left = dict(self.old)
        self.right = dict(self.old)
        for name in scope.MERGED_SOURCE_CONFLICTS:
            self.left[name] = row("2")
            self.right[name] = row("3")
        self.left["Lean/Direct.lean"] = row("4")
        self.right["Lean/Native.lean"] = row("5")
        self.left["Lean/Shared.lean"] = self.right["Lean/Shared.lean"] = row("6")
        self.base = scope.merge_parents(self.old, self.left, self.right, self.active)
        self.current = {**self.base, **{p: row("7") for p in scope.EDITED | scope.ADDED}}
        self.policy = {
            "schema": scope.POLICY_SCHEMA,
            "blobs": {name: row("7")[2] for name in scope.EDITED | {scope.TEST}},
            "validator_template_sha256": "8" * 64,
        }

    def inspect(self):
        return scope.classify(self.base, self.current, self.active, self.policy)

    def test_preserves_identical_and_one_sided_mathematics(self):
        for name, digit in (("Direct", "4"), ("Native", "5"), ("Shared", "6")):
            self.assertEqual(self.base[f"Lean/{name}.lean"], row(digit))
        self.assertEqual(self.inspect()["edited"], sorted(scope.EDITED))

    def test_rejects_a_divergent_mathematical_origin(self):
        self.left["Lean/Shared.lean"] = row("9")
        with self.assertRaisesRegex(Exception, "merge conflicts"):
            scope.merge_parents(self.old, self.left, self.right, self.active)

    def test_generated_right_preimage_and_refresh(self):
        path = "generated/example.json"
        self.left[path], self.right[path] = row("4"), row("5")
        merged = scope.merge_parents(self.old, self.left, self.right, self.active)
        self.assertEqual(merged[path], row("5"))
        self.current[path] = row("9")
        self.assertEqual(self.inspect()["generated"], [path])

    def test_rejects_inconsistent_archived_index_or_matched_shard(self):
        for name in (min(self.frozen), min(scope.REGISTERED_SHARDS)):
            with self.subTest(name=name):
                self.left[name] = row("9")
                with self.assertRaisesRegex(Exception, "matched historical"):
                    scope.merge_parents(self.old, self.left, self.right, self.active)
                self.left[name] = self.old[name]

    def test_rejects_modified_matched_shard_in_new_tree(self):
        name = min(scope.REGISTERED_SHARDS)
        self.current[name] = row("9")
        with self.assertRaisesRegex(Exception, "protected source change"):
            self.inspect()
        with self.assertRaisesRegex(Exception, "protected source"):
            scope.generated_delta(self.base, {**self.base, name: row("9")}, self.active)

    def test_rejects_unsealed_workflow_bytes(self):
        self.current[min(scope.EDITED)] = row("9")
        with self.assertRaisesRegex(Exception, "Unsealed authored source"):
            self.inspect()

    def test_rejects_source_forgery_and_inventory_drift(self):
        self.current["Lean/Native.lean"] = row("9")
        with self.assertRaisesRegex(Exception, "protected source change"):
            self.inspect()
        self.current["Lean/Native.lean"] = self.base["Lean/Native.lean"]
        self.current.pop("Lean/Direct.lean")
        with self.assertRaisesRegex(Exception, "Missing, extra"):
            self.inspect()

    def test_rejects_generated_mode_drift(self):
        self.current["generated/example.json"] = row("9", "100755")
        with self.assertRaisesRegex(Exception, "type or mode"):
            self.inspect()

    def test_rejects_a_policy_with_unreviewed_authored_path(self):
        self.policy["blobs"]["Lean/Native.lean"] = row("5")[2]
        with self.assertRaisesRegex(Exception, "authored path seal"):
            self.inspect()

    def test_repair_successor_is_exact_and_preserves_all_other_paths(self):
        original = {**{p: row("1") for p in scope.REPAIR_EDITED},
                    "Lean/Production.lean": row("3"), **{p: row("4") for p in self.active | self.frozen}}
        current = {**original, **{p: row("2") for p in scope.REPAIR_EDITED | {scope.REPAIR_POLICY}}}
        policy = {"schema": scope.REPAIR_POLICY_SCHEMA, "base": scope.REPAIR_BASE,
                  "tree": scope.REPAIR_TREE, "blobs": {p: current[p][2] for p in scope.REPAIR_EDITED-{scope.VALIDATOR}},
                  "validator_template_sha256": "8"*64}
        scope.classify_repair(original, current, self.active, policy)
        for p in ("Lean/Production.lean", min(scope.REGISTERED_SHARDS), min(self.frozen)):
            with self.subTest(path=p), self.assertRaisesRegex(Exception, "protected repair"):
                scope.classify_repair(original, dict(current, **{p: row("9")}), self.active, policy)
        with self.assertRaisesRegex(Exception, "Unsealed repair"):
            scope.classify_repair(original, dict(current, **{min(scope.REPAIR_EDITED-{scope.VALIDATOR}): row("9")}), self.active, policy)
        missing = dict(current)
        missing.pop(scope.REPAIR_POLICY)
        with self.assertRaisesRegex(Exception, "inventory differs"):
            scope.classify_repair(original, missing, self.active, policy)


if __name__ == "__main__":
    unittest.main()

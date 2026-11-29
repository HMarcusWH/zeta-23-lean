"""Regress the native-window source and canonical product admission boundaries."""
from __future__ import annotations

import unittest

from . import native_window_scope as scope


def row(blob="1" * 40, mode="100644", kind="blob"):
    return mode, kind, blob


class NativeWindowScopeTests(unittest.TestCase):
    def setUp(self):
        self.base = {name: row() for name in scope.EDITED}
        self.base.update({"historical.lean": row(), "active.json": row(), "frozen.json": row()})
        self.base[scope.RESTORED_ZERO_CONVERSION] = row()
        self.original_base = dict(self.base)
        self.original = {**self.original_base, "candidate.lean": row()}
        self.original["historical.lean"] = row("2" * 40)
        self.original[scope.RESTORED_ZERO_CONVERSION] = row("2" * 40)
        self.current = dict(self.original)
        self.current.update({name: row("3" * 40) for name in scope.ADDED | scope.EDITED})
        self.current[scope.RESTORED_ZERO_CONVERSION] = self.base[scope.RESTORED_ZERO_CONVERSION]
        self.active = {"active.json"}

    def inspect(self):
        return scope.classify(self.base, self.original_base, self.original, self.current, self.active)

    def test_accepts_exact_authored_scope_and_named_generated_change(self):
        self.current["active.json"] = row("4" * 40)
        self.assertEqual(self.inspect(), {
            "added": sorted(scope.ADDED | {"candidate.lean"}),
            "edited": sorted(scope.EDITED | {"historical.lean"}),
            "generated": ["active.json"], "deleted": [],
        })

    def test_inherits_new_compact_policy_without_claiming_native_edits(self):
        self.base["compact-policy.json"] = row("4" * 40)
        self.current["compact-policy.json"] = self.base["compact-policy.json"]
        self.base["active.json"] = row("5" * 40)
        self.current["active.json"] = self.base["active.json"]
        delta = self.inspect()
        self.assertNotIn("compact-policy.json", delta["added"] + delta["edited"])
        self.assertEqual(delta["generated"], [])
        self.current["compact-policy.json"] = row("6" * 40)
        with self.assertRaisesRegex(Exception, "authored source delta"):
            self.inspect()

    def test_rejects_extra_or_missing_source_paths(self):
        self.current["unreviewed.lean"] = row()
        with self.assertRaisesRegex(Exception, "source path"):
            self.inspect()
        self.current.pop("unreviewed.lean")
        self.current.pop("candidate.lean")
        with self.assertRaisesRegex(Exception, "source path"):
            self.inspect()

    def test_rejects_frozen_product_edits(self):
        self.current["frozen.json"] = row("4" * 40)
        with self.assertRaisesRegex(Exception, "authored source delta"):
            self.inspect()

    def test_rejects_unrestored_historical_zero_conversion(self):
        key = scope.RESTORED_ZERO_CONVERSION
        self.current[key] = self.original[key]
        with self.assertRaisesRegex(Exception, "retain its original blob"):
            self.inspect()

    def test_rejects_changed_base_origin_even_when_candidate_matches(self):
        key = scope.RESTORED_ZERO_CONVERSION
        self.current[key] = self.base[key] = row("6" * 40)
        with self.assertRaisesRegex(Exception, "retain its original blob"):
            self.inspect()

    def test_rejects_mode_and_object_kind_changes(self):
        for mode, kind in (("100755", "blob"), ("120000", "blob"), ("100644", "tree")):
            with self.subTest(mode=mode, kind=kind):
                self.current["active.json"] = row("4" * 40, mode=mode, kind=kind)
                with self.assertRaisesRegex(Exception, "source mode or object kind"):
                    self.inspect()

    def test_rejects_authorized_source_that_overlaps_product_inventory(self):
        self.active.add("candidate.lean")
        with self.assertRaisesRegex(Exception, "scope overlaps"):
            self.inspect()

    def test_rejects_undeclared_classification_path(self):
        with self.assertRaisesRegex(Exception, "exact additions"):
            scope.exact_rules(scope.ADDED | {"unreviewed.lean"})


if __name__ == "__main__":
    unittest.main()

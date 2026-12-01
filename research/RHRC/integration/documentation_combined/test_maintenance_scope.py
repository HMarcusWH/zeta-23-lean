"""Adversarial tests for the maintenance source and archive boundary."""
import hashlib
from pathlib import Path
import re
import subprocess
import unittest
from urllib.parse import unquote, urlsplit

from . import maintenance_scope as scope
from ..documentation_2026_11_21.check_documentation import anchors, without_fences


def row(value="1", mode="100644"):
    return mode, "blob", value * 40


class MaintenanceScopeTests(unittest.TestCase):
    def test_archive_only_adds_exact_paths(self):
        old = {"production.lean": row()}
        new = {**old, "papers/example.pdf": row("2")}
        scope.exact_additions(old, new, {"papers/example.pdf"})
        with self.assertRaisesRegex(Exception, "protected source"):
            scope.exact_additions(old, {**new, "production.lean": row("3")}, {"papers/example.pdf"})
        with self.assertRaisesRegex(Exception, "inventory"):
            scope.exact_additions(old, {**new, "other": row()}, {"papers/example.pdf"})
        with self.assertRaisesRegex(Exception, "mode"):
            scope.exact_additions(old, {**new, "papers/example.pdf": row("2", "100755")}, {"papers/example.pdf"})

    def setup_rows(self):
        self.active = set(scope.integrated.REGISTERED_SHARDS) | {"generated/example.json"}
        self.doc = {p: row() for p in scope.EDITED | self.active | {"production.lean", "frozen.pdf"}}
        self.current = {**self.doc, **{p: row("2") for p in scope.EDITED | scope.ADDED}}
        pin = ('POLICY_SHA256 = "' + scope.POLICY_SHA256 + '"\n').encode()
        self.current[scope.SELF] = row("3")
        self.blobs = {row("2")[2]: b"reviewed", row("3")[2]: pin}
        self.policy = {"schema": scope.SCHEMA, "base": scope.BASE, "tree": scope.BASE_TREE,
                       "docs": scope.DOCS, "docs_tree": scope.DOCS_TREE,
                       "sha256": {p: hashlib.sha256(b"reviewed").hexdigest() for p in scope.EDITED | {scope.TEST, scope.RELAY}},
                       "validator_template_sha256": hashlib.sha256(b'POLICY_SHA256 = "<maintenance-policy-sha256>"\n').hexdigest()}

    def inspect(self):
        return scope.classify_maintenance(self.doc, self.current, self.active,
                                          self.policy, self.blobs.__getitem__)

    def test_maintenance_exact_scope_and_protected_shards(self):
        self.setup_rows()
        self.assertEqual(self.inspect()["edited"], sorted(scope.EDITED))
        self.current["generated/example.json"] = row("4")
        self.assertEqual(self.inspect()["generated"], ["generated/example.json"])
        for p in ("production.lean", "frozen.pdf", min(scope.integrated.REGISTERED_SHARDS)):
            old = self.current[p]
            self.current[p] = row("9")
            with self.subTest(path=p), self.assertRaisesRegex(Exception, "protected maintenance"):
                self.inspect()
            self.current[p] = old

    def test_maintenance_rejects_missing_policy_and_unsealed_edits(self):
        self.setup_rows()
        self.current.pop(scope.POLICY)
        with self.assertRaisesRegex(Exception, "inventory"):
            self.inspect()
        self.current[scope.POLICY] = row("2")
        self.policy["sha256"][min(scope.EDITED)] = "0" * 64
        with self.assertRaisesRegex(Exception, "Unsealed"):
            self.inspect()

    def test_current_reader_links(self):
        root = Path(__file__).resolve().parents[4]
        raw = subprocess.check_output(["git", "-C", str(root), "ls-files", "-z"])
        files = {x.decode() for x in raw.split(b"\0") if x}
        dirs = {parent.as_posix() for p in files for parent in Path(p).parents}
        pattern = re.compile(r"\[[^\]\n]*\]\((<[^>\n]+>|[^\s)]+)(?:\s+[\"'][^\"']*[\"'])?\)")
        # Preserve the historical reader-link checker as well; this checks
        # the new exact reviewed document scope, including the new archive.
        import html
        failures = []
        for p in sorted(scope.DOC_PATHS | {"papers/2026-11-29/README.md"}):
            body = without_fences((root / p).read_text(encoding="utf-8"))
            for m in pattern.finditer(body):
                dest = urlsplit(html.unescape(m[1].strip("<>")))
                if dest.scheme or dest.netloc:
                    continue
                path = unquote(dest.path)
                target = ((root / path.lstrip("/")) if path.startswith("/") else (root / p).parent / path) if path else root / p
                try:
                    name = target.resolve().relative_to(root.resolve()).as_posix()
                except ValueError:
                    failures.append((p, m[1], "outside repository"))
                    continue
                if name not in files and name not in dirs:
                    failures.append((p, m[1], "missing target"))
                elif dest.fragment and name.endswith(".md") and target.is_file() and unquote(dest.fragment) not in anchors(target.read_text(encoding="utf-8")):
                    failures.append((p, m[1], "missing anchor"))
        self.assertEqual(failures, [], "Broken current documentation links")


if __name__ == "__main__":
    unittest.main()

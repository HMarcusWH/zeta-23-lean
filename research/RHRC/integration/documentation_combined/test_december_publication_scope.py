"""Controls for the publication policy's preimages, byte seals and generated-only successors."""
from hashlib import sha256
import json
import re
import unittest

from . import december_publication_scope as december
from . import merge_all_scope as integrated
from ..opica_composition.canonical import ContractError


class PublicationScopeTests(unittest.TestCase):
    def setUp(self):
        self.old = {"guide.md": ("100644", "blob", "a" * 40)}
        self.delta = {"added": {"papers/index.md": "b" * 40}, "edited": {"guide.md": "c" * 40}}

    def test_matches_exact_file_blobs(self):
        authored = december.apply_reviewed_delta(self.old, self.delta)
        self.assertEqual(authored, {"guide.md": ("100644", "blob", "c" * 40),
                                    "papers/index.md": ("100644", "blob", "b" * 40)})
        self.assertEqual(self.old["guide.md"][2], "a" * 40)

    def test_changed_blob_modes_noops_and_wrong_preimages_reject(self):
        for delta in ({"added": {"guide.md": "b" * 40}, "edited": {}},
                      {"added": {}, "edited": {"absent.md": "c" * 40}},
                      {"added": {}, "edited": {"guide.md": "a" * 40}},
                      {"added": {}, "edited": {"guide.md": "short"}}):
            with self.subTest(delta=delta), self.assertRaises(ContractError):
                december.apply_reviewed_delta(self.old, delta)
        with self.assertRaises(ContractError):
            december.apply_reviewed_delta({"guide.md": ("120000", "blob", "a" * 40)}, self.delta)

    def test_validator_pin_and_rest_of_its_source_are_checked(self):
        pin = "d" * 64
        raw = ('POLICY_SHA256 = "' + pin + '"\ncheck()\n').encode()
        expected = sha256(b'POLICY_SHA256 = "<december-policy-sha256>"\ncheck()\n').hexdigest()
        december.validate_template(raw, pin, expected)
        for altered in (raw.replace(b"check()", b"pass"), raw + raw, raw.replace(b"d" * 64, b"e" * 64)):
            with self.subTest(altered=altered), self.assertRaises(ContractError):
                december.validate_template(altered, pin, expected)

    def test_only_named_generated_products_can_change_after_the_review(self):
        authored = december.apply_reviewed_delta(self.old, self.delta)
        shard = min(integrated.REGISTERED_SHARDS)
        authored.update({p: ("100644", "blob", "d" * 40) for p in ("generated.json", shard)})
        active = {shard, "generated.json"}
        candidate = {**authored, "generated.json": ("100644", "blob", "e" * 40)}
        self.assertEqual(integrated.generated_delta(authored, candidate, active), ["generated.json"])
        for path in ("papers/index.md", shard, "unlisted.json"):
            with self.subTest(path=path), self.assertRaises(ContractError):
                integrated.generated_delta(authored, {**candidate, path: ("100644", "blob", "e" * 40)}, active)

    def test_first_matching_classes_for_artifact_families(self):
        rules = json.loads((integrated.combined.REPO / integrated.CLASSES).read_text())["rules"]
        samples = {
            "01-Example.pdf": "december_2026_papers",
            "master/Canonical_Weil_Journal.pdf": "december_2026_papers",
            "editorial-sources/26.tex": "december_2026_editable_sources",
            "master/Canonical_Weil_Editable_Source.zip": "december_2026_editable_sources",
            "master/companion-download/part-06.bin": "december_2026_companion_segments",
            "master/Canonical_Weil_Statement_Map_2026-12-04.csv": "december_2026_correspondence",
            "MANIFEST.json": "december_2026_manifests",
            "master/MANIFEST.json": "december_2026_manifests",
            "master/companion-download/assemble_companion.py": "december_2026_assembly",
        }
        for name, expected in samples.items():
            with self.subTest(name=name):
                path = december.RELEASE_DIRECTORY + name
                rule = next(row for row in rules if re.search(row["pattern"], path))
                self.assertEqual((rule["id"], rule["trust_zone"]), (expected, "AUDIT_ONLY"))

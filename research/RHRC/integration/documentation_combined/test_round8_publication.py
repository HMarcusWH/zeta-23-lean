"""Regression controls for the frozen Round 8 copies and Step 4 source citations."""

from collections import Counter
import posixpath
import unittest
from unittest.mock import patch

from . import check_round8_publication as review


class Round8PublicationTests(unittest.TestCase):
    def test_only_reviewed_math_is_excluded(self):
        path = review.STEP4 + "dual/source/Source.md"
        body = "\n" * 45 + "$[X,K_-](I+K_+)$ [real $x$](missing.md)\n[ref]: other.md\n<img src='image.png'>"
        self.assertEqual(list(review.links(path, body)), ["missing.md", "other.md", "image.png"])
        self.assertIn("I+K_+", list(review.links("docs/new.md", body)))
        with self.assertRaisesRegex(ValueError, "Missing reviewed TeX"):
            list(review.links(path, body.replace("$", "")))

    def test_all_nine_formulae_are_present(self):
        removed = 0
        for path, lines in review.TEX_LINES.items():
            body = review.read_guide(path)
            before = len(review.publication.LINK.findall(body))
            difference = before - len(list(review.links(path, body)))
            self.assertEqual(difference, len(lines))
            removed += difference
        self.assertEqual(removed, 9)

    def test_changed_reviewed_source_is_rejected(self):
        with patch.object(review, "git", return_value=b"different snapshot"):
            with self.assertRaisesRegex(ValueError, "Reviewed source changed"):
                review.read_guide(next(iter(review.COPIES)))

    def test_relocation_requires_identical_original(self):
        path = next(iter(review.COPIES))
        with patch.object(review, "git", return_value=b"source"), patch.object(
            type(review.ROOT), "read_bytes", side_effect=[b"source", b"edited"]
        ):
            with self.assertRaisesRegex(ValueError, "Relocated copy differs"):
                review.read_guide(path)

    def test_every_correction_is_visible(self):
        relocated = Counter()
        for path, original in review.COPIES.items():
            for url in review.links(path, review.read_guide(path)):
                if not review.urlsplit(url).scheme:
                    target = posixpath.join(posixpath.dirname(original), url)
                    relocated[posixpath.relpath(target, "docs")] += 1
        corrected = Counter(review.PIN_EDITS.values())
        published = Counter(review.links(review.ERRATA, review.read_guide(review.ERRATA)))
        self.assertEqual(len(corrected), 10)
        review.check_errata(relocated, corrected, published)
        for link in relocated | corrected:
            with self.subTest(link=link), self.assertRaisesRegex(ValueError, "missing reader corrections"):
                review.check_errata(relocated, corrected, published - Counter([link]))

    def test_pin_edits_match_only_one_guide_and_full_url(self):
        for (path, old), fixed in review.PIN_EDITS.items():
            self.assertIn(old, list(review.links(path, review.read_guide(path))))
            self.assertEqual(old.split("#")[0], fixed.split("#")[0])
            self.assertNotIn(("docs/new.md", old), review.PIN_EDITS)
            self.assertNotIn((path, old + "0"), review.PIN_EDITS)

    def test_unlisted_ranges_still_fail(self):
        revision = review.SEALED
        with patch.object(review.publication, "source_text", return_value="one\ntwo\n"):
            with self.assertRaisesRegex(ValueError, "exceeds source range"):
                review.check_pins({("blob", revision, "README.md", "L1-L3")}, False)

    def test_pin_object_type_and_missing_commit(self):
        with self.assertRaisesRegex(ValueError, "Wrong Git object type"):
            review.check_pins({("tree", review.SEALED, "README.md", "")}, False)
        with self.assertRaisesRegex(ValueError, "Missing immutable Git commit"):
            review.check_pins({("blob", "0" * 40, "README.md", "")}, False)


if __name__ == "__main__":
    unittest.main()

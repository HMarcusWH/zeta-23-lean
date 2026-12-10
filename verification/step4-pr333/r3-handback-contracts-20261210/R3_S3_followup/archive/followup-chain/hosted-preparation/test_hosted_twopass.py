#!/usr/bin/env python3
"""Synthetic archive and exact-path controls; no Lean or remote writes."""
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

import hosted_twopass as h


class Controls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='s3-hosted-archive-controls-')
        self.base = Path(self.temp.name)
        self.r = object.__new__(h.Run)
        self.r.root = self.base / 'evidence'
        self.r.root.mkdir()
        (self.r.root / 'archive').mkdir()
        (self.r.root / 'receipts').mkdir()
        (self.r.root / 'shared-packages').mkdir()
        self.r.live = self.r.root / 'live'
        self.r.a = SimpleNamespace(stage=self.base / 'stage', kernel_stage=self.base / 'kernel-stage',
                                   source_receipt=self.base / 'source.json', head='a' * 40)
        self.r.repo = self.base / 'repo'
        for root in (self.r.a.stage, self.r.a.kernel_stage, self.r.live):
            root.mkdir()
            (root / 'source.lean').write_bytes(b'synthetic metadata only\n')
        for stage in (self.r.a.stage, self.r.a.kernel_stage):
            (stage / '.lake/build').mkdir(parents=True)
            (stage / '.lake/build/Control.olean').write_bytes(b'synthetic object bytes\n')
            (stage / '.lake/packages').symlink_to(self.r.root / 'shared-packages', target_is_directory=True)

    def tearDown(self):
        self.temp.cleanup()

    def test_archive_restore_preserves_bytes_paths_and_modes(self):
        before = [h.inventory(p) for p in (self.r.a.stage, self.r.a.kernel_stage, self.r.live)]
        self.r.archive('a')
        self.assertFalse(self.r.a.stage.exists())
        self.r.restore('a')
        self.assertEqual(before, [h.inventory(p) for p in (self.r.a.stage, self.r.a.kernel_stage, self.r.live)])
        self.r.archive('a', first=False)

    def test_archive_cannot_overwrite_prior_pass(self):
        self.r.archive('a')
        with self.assertRaises(FileExistsError):
            self.r.archive('a')

    def test_restore_rejects_mutated_raw_object(self):
        self.r.archive('a')
        (self.r.root / 'archive/a/stage/.lake/build/Control.olean').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError, 'archived bytes changed'):
            self.r.restore('a')

    def test_rearchive_rejects_mutated_source(self):
        self.r.archive('a')
        self.r.restore('a')
        (self.r.a.stage / 'source.lean').write_bytes(b'changed source')
        with self.assertRaisesRegex(ValueError, 'rehydrated evidence changed'):
            self.r.archive('a', first=False)

    def test_inventory_records_symlink_target_without_following(self):
        target = self.r.root / 'shared-packages'
        (target / 'unrelated').write_bytes(b'not part of source/object archive')
        rows = h.inventory(self.r.a.stage)
        self.assertEqual(rows['.lake/packages'], {'symlink': str(target)})
        self.assertNotIn('.lake/packages/unrelated', rows)

    def test_fresh_copy_has_identical_source_and_no_inherited_objects(self):
        calls = []
        self.r.q = SimpleNamespace(identity=lambda repo, head: {'head': head, 'tree': 'b' * 40},
            source_receipt=lambda stage, receipt, identity: calls.append((stage, receipt, identity)))
        self.r.archive('a')
        self.r.copy_fresh_stages()
        self.assertEqual(len(calls), 2)
        for stage in (self.r.a.stage, self.r.a.kernel_stage):
            self.assertEqual((stage / 'source.lean').read_bytes(), b'synthetic metadata only\n')
            self.assertFalse(any(stage.rglob('*.olean*')))
            self.assertEqual((stage / '.lake/packages').resolve(), self.r.root / 'shared-packages')

    def test_move_requires_exclusive_destination(self):
        a, b = self.base / 'a', self.base / 'b'
        a.mkdir(); b.mkdir()
        with self.assertRaisesRegex(ValueError, 'nonexclusive'):
            h.move(a, b)

    def test_save_cannot_overwrite_raw_receipt(self):
        path = self.base / 'receipt.json'
        h.save(path, {'first': True})
        with self.assertRaises(FileExistsError):
            h.save(path, {'second': True})
        self.assertEqual(json.loads(path.read_text()), {'first': True})


if __name__ == '__main__':
    unittest.main()

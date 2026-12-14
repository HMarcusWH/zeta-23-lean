"""Execution identity controls: copied hostnames and job labels are not boots."""
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

import execution_identity as identity


class ExecutionIdentityControls(unittest.TestCase):
    def record(self, boot="11111111-1111-4111-8111-111111111111"):
        return {"host_schema": identity.SCHEMA, "hostname": "reused-vm-image", "kernel_boot_id": boot}

    def test_live_linux_kernel_source_is_required(self):
        with patch.object(identity.sys, "platform", "linux"), patch.object(
                Path, "read_text", return_value=self.record()["kernel_boot_id"] + "\n") as read:
            result = identity.host_identity()
            read.assert_called_once_with(encoding="ascii")
            self.assertEqual(result["kernel_boot_id"], self.record()["kernel_boot_id"])
        with patch.object(identity.sys, "platform", "linux"), patch.object(
                Path, "read_text", side_effect=FileNotFoundError):
            with self.assertRaises(FileNotFoundError):
                identity.host_identity()

    def test_distinct_boots_can_share_an_image_hostname(self):
        self.assertTrue(identity.different_hosts(self.record(), self.record(
            "22222222-2222-4222-8222-222222222222")))
        self.assertFalse(identity.different_hosts(self.record(), self.record()))

    def test_labels_and_missing_platform_id_do_not_create_another_host(self):
        first, second = self.record(), self.record()
        first.update(run_id="1", job="a", runner_name="one")
        second.update(run_id="2", job="b", runner_name="two")
        self.assertFalse(identity.different_hosts(first, second))
        self.assertFalse(identity.different_hosts(self.record(None), self.record()))
        self.assertFalse(identity.different_hosts(self.record(None), self.record(None)))

    def test_malformed_identity_and_legacy_shape_are_rejected(self):
        for key, value in (("host_schema", "UNKNOWN"), ("hostname", ""),
                           ("kernel_boot_id", "label-a"), ("kernel_boot_id", True),
                           ("kernel_boot_id", "00000000-0000-0000-0000-000000000000")):
            bad = deepcopy(self.record())
            bad[key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                identity.different_hosts(self.record(), bad)
        bad = self.record()
        del bad["kernel_boot_id"]
        with self.assertRaises(ValueError):
            identity.different_hosts(self.record(), bad)


if __name__ == "__main__":
    unittest.main()

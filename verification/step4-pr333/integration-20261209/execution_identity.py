"""Read actual execution-host identity without changing Lean's logical paths.

Hosted VM images can reuse a hostname. Linux's kernel boot ID distinguishes
those executions without accepting workflow labels or a caller-provided nonce
as evidence of another machine. Other platforms retain the host/path rule.
"""
from pathlib import Path
import re
import socket
import sys

SCHEMA = "PR333_EXECUTION_HOST_V1"
BOOT_ID = Path("/proc/sys/kernel/random/boot_id")
UUID = re.compile(r"[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}\Z")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def validate_host(record):
    require(isinstance(record, dict) and record.get("host_schema") == SCHEMA,
            "unsupported execution-host identity")
    require(isinstance(record.get("hostname"), str) and bool(record["hostname"].strip()),
            "missing execution hostname")
    boot = record.get("kernel_boot_id")
    require("kernel_boot_id" in record and (boot is None or
            (isinstance(boot, str) and UUID.fullmatch(boot) is not None and
             boot != "00000000-0000-0000-0000-000000000000")),
            "invalid execution kernel boot ID")


def host_identity():
    # A missing/malformed Linux kernel source is an error, never a fallback to
    # GITHUB_JOB, REPEAT, RUNNER_NAME or an invented UUID.
    boot = BOOT_ID.read_text(encoding="ascii").strip() if sys.platform == "linux" else None
    result = {"host_schema": SCHEMA, "hostname": socket.gethostname(), "kernel_boot_id": boot}
    validate_host(result)
    return result


def different_hosts(first, second):
    validate_host(first)
    validate_host(second)
    return first["hostname"] != second["hostname"] or (
        first["kernel_boot_id"] is not None and second["kernel_boot_id"] is not None and
        first["kernel_boot_id"] != second["kernel_boot_id"])

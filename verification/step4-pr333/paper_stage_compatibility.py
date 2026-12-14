"""Verify an explicitly selected stage-only paper compatibility receipt."""

import importlib.util
import json
from pathlib import Path

from closure_successor import sha256
from m36_policy import require

COMPATIBILITY = Path(__file__).resolve().parent / "integration-20261209/analytic/compatibility"


def load(name):
    source = COMPATIBILITY / (name + ".py")
    spec = importlib.util.spec_from_file_location("paper_stage_" + name, source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def exercise(original, effective, identity):
    """Verify the exact delivered transformation and the named stock predecessor."""
    data = json.loads(effective.read_bytes())
    driver = load("apply")
    driver.validate_link(data)
    link = data["integration_compatibility"]
    require(data["head"] == identity["head"] and data["tree"] == identity["tree"],
            "paper compatibility receipt belongs to a different source tree")
    require(original.read_bytes() == Path(link["predecessor_receipt"]).read_bytes(),
            "effective paper source does not descend from this preparation receipt")
    return data, {
        "predecessor_receipt_sha256": sha256(original),
        "effective_receipt_sha256": sha256(effective),
        "compatibility_manifest_sha256": link["manifest_sha256"],
        "compatibility_driver_sha256": sha256(COMPATIBILITY / "apply.py"),
    }

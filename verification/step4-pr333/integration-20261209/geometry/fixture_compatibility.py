"""Authenticated notation-scope repair for two literal S34 staging fixtures.

The repository fixtures retain their original bytes.  Lean 4.35 needs the
InnerProductSpace notation scope to parse their explicit complex inner product.
Only the named scope declaration changes in the fresh stage; every proposition,
binder, import and mathematical expression remains byte-identical.
"""

from __future__ import annotations

import hashlib


SCHEMA = "PR333_S34_FIXTURE_NOTATION_COMPATIBILITY_V1"
SOURCE_PATH = "verification/step4-pr333/integration-20261209/geometry/fixture_compatibility.py"
ORIGINAL_SCOPE = b"open scoped Matrix ComplexOrder BigOperators\n"
STAGED_SCOPE = b"open scoped Matrix ComplexOrder BigOperators InnerProductSpace\n"
FIXTURES = {
    "verification/step4-pr333/expected/JointReceiptCompatibilityExpected.lean": {
        "freeze": "5793b631385bc572190119453e1bfef29d4703e1",
        "module": "Step4PR333Expected.JointReceiptCompatibilityExpected",
        "original_blob": "fb99ae6cd123bb939c4eb4deea38ab2530331893",
        "staged_blob": "739ddae2dffb6c9bc3c76742c22df85cb907c428",
    },
    "verification/step4-pr333/integration-20261209/geometry/expected/S34SourceJoinExpected.lean": {
        "freeze": None,
        "module": "Step4PR333IntegrationExpected.S34SourceJoinExpected",
        "original_blob": "8e78aa0c46916a30be3eb0dd2e28b4093050f3d5",
        "staged_blob": "3e37bd4a418b4b020442e7d027921ab89802f7e1",
    },
}


def blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def materialize(path: str, original: bytes) -> tuple[bytes, dict]:
    if path not in FIXTURES:
        raise ValueError("unregistered S34 fixture compatibility path: " + path)
    expected = FIXTURES[path]
    if blob(original) != expected["original_blob"]:
        raise ValueError("S34 fixture compatibility preimage differs: " + path)
    if original.count(ORIGINAL_SCOPE) != 1:
        raise ValueError("S34 fixture notation scope is not unique: " + path)
    staged = original.replace(ORIGINAL_SCOPE, STAGED_SCOPE, 1)
    if blob(staged) != expected["staged_blob"]:
        raise ValueError("S34 fixture compatibility postimage differs: " + path)
    record = {
        "schema": SCHEMA,
        "source": path,
        **expected,
        "original_sha256": hashlib.sha256(original).hexdigest(),
        "staged_sha256": hashlib.sha256(staged).hexdigest(),
        "stage_path": expected["module"].replace(".", "/") + ".lean",
        "change": "OPEN_INNER_PRODUCT_SPACE_NOTATION_SCOPE_ONLY",
    }
    return staged, record

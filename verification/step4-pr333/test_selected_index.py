"""Source-only controls for the focused selected-index qualifier.

Six Python fixture-tamper rejections are distinct from the six generated
Lean exact-type negative controls. This script does not execute Lean.
"""

import ast
import hashlib
import json
import tempfile
from pathlib import Path

import qualify_selected_index as selected


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run():
    ast.parse(Path(selected.__file__).read_text())
    original = selected.EXPECTED
    raw = original.read_text()
    supply = selected.statement()
    mutations = [
        raw.replace("δ ≤ 5 *", "δ ≤ 6 *"),
        raw.replace("(D : Data P),", "(D : Data P) (p : ℕ),"),
        raw.replace("δ ≤ 5 *", "0 ≤ δ ∧ δ ≤ 5 *"),
        raw.replace("D.IndexLe w.y δ", "True"),
        raw.replace("Real.log (1 + D.b ^ 2)", "Real.log (1 + D.b ^ 3)"),
        raw + "\n",
    ]
    with tempfile.TemporaryDirectory(prefix="selected-index-source-controls-") as name:
        temp = Path(name)
        out = temp / "out"
        out.mkdir()
        sentinel = out / "selected-index.json"
        sentinel.write_text("prior evidence\n")
        try:
            selected.main(temp / "stage", out)
        except ValueError as exc:
            require("new or empty" in str(exc), "unexpected output-reuse failure")
        else:
            raise ValueError("nonempty output directory accepted")
        require(sentinel.read_text() == "prior evidence\n", "prior receipt changed")
        changed = temp / "Expected.lean"
        try:
            selected.EXPECTED = changed
            for value in mutations:
                require(value != raw, "fixture tamper mutation was a no-op")
                changed.write_text(value)
                try:
                    selected.statement()
                except ValueError as exc:
                    require("fixture changed" in str(exc), "unexpected fixture-tamper failure")
                else:
                    raise ValueError("mutated independent fixture accepted")
        finally:
            selected.EXPECTED = original
    probe = selected.controls(supply)
    return {
        "scope": "PYTHON_SOURCE_CONTROLS_ONLY",
        "python_syntax_and_import": "PASS", "fixture_blob": selected.EXPECTED_BLOB,
        "python_fixture_tampers_rejected": len(mutations),
        "prior_receipt_preserved": True, "nonempty_output_rejected": True,
        "lean_negative_types_generated": len(selected.negative_types(supply)),
        "lean_control_source_sha256": hashlib.sha256(probe.encode()).hexdigest(),
        "lean_negative_controls": "NOT_RUN", "stock_lean": "NOT_RUN",
        "alternate_kernel": "NOT_RUN", "proof_authority": False,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))

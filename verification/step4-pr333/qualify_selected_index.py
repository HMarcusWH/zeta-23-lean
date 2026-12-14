"""Qualify the conditional selected-index terminal against a literal fixture.

The assembly freeze d9113866 predates its witness carrier. This separate
clean-stage gate preserves that freeze and authenticates the carrier against
35de178d plus one explicit binder in a subsequent, unrelated definition.
A pass establishes a conditional terminal only, never its open supplier.
"""

import argparse
import hashlib
from pathlib import Path

from closure_successor import sha256
from m36_policy import require
from qualify_paper import qualify
from s3_execution import git, identity, run, save

BASE = "35de178dbbca5700ec884f368ec7849075a296fe"
CARRIER_REVISION = "87d30e9c530301f491de678e0ff41a104a3f3998"
CONT = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
S34P = "Zeta23Arithmetic.Research.Step4Compression.S34Plus."
ROOT = S34P + "riemannHypothesis_s34plus_joint_covolume_of_selected_index"
PREFIX = CONT + "M48SelectedPrefix"
DISPLACEMENT = "Zeta23.Step4Compression.Common.Displacement"
EXPECTED = Path(__file__).resolve().parent / "expected/SelectedIndexSupplyExpected.lean"
EXPECTED_BLOB = "6e8176fbc4e7321550fadfe83b3bea56b3b00e58"
MARKER = "S34_SELECTED_INDEX_NEGATIVE_REJECTED "
HYPOTHESIS = "S34_SELECTED_INDEX_HYPOTHESIS_EXACT"


def interface_binding(head):
    """Reconstruct the only permitted edit after the literal supply definition."""
    git("--no-replace-objects", "merge-base", "--is-ancestor", BASE, CARRIER_REVISION)
    git("--no-replace-objects", "merge-base", "--is-ancestor", CARRIER_REVISION, head)
    before = "  ∀ p [Fact p.Prime], p ∈ places → ∀ (ι : PadicPlace p) ϑ,\n".encode()
    after = before.replace(" ϑ,".encode(), " (ϑ : D.MFoldTwist),".encode())
    files = {}
    for module in (PREFIX, DISPLACEMENT):
        path = module.replace(".", "/") + ".lean"
        original, reviewed, current = (
            git("--no-replace-objects", "show", rev + ":" + path)
            for rev in (BASE, CARRIER_REVISION, head))
        expected = original
        if module == PREFIX:
            require(original.count(before) == 1 and
                    0 <= original.find(b"def M48SelectedIndexSupply : Prop") <
                    original.find(b"def M48ExceptionalMatricesOn ") < original.index(before),
                    "selected-index binder location differs")
            expected = original.replace(before, after)
        require(reviewed == current == expected, "selected-index interface drift: " + module)
        files[path] = {"original_sha256": hashlib.sha256(original).hexdigest(),
                       "effective_sha256": hashlib.sha256(expected).hexdigest()}
    return {"baseline": BASE, "effective_revision": CARRIER_REVISION, "files": files}


def statement():
    raw = EXPECTED.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(blob == EXPECTED_BLOB, "independent selected-index fixture changed")
    source = raw.decode("utf-8")
    begin, end = "  -- BEGIN SELECTED_INDEX_SUPPLY\n", "  -- END SELECTED_INDEX_SUPPLY"
    require(source.count(begin) == source.count(end) == 1, "ambiguous fixture markers")
    result = source.split(begin, 1)[1].split(end, 1)[0].strip()
    require("M48SelectedIndexSupply" not in result, "candidate-defined expected hypothesis")
    return result


def negative_types(supply):
    cap = "δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget ∧\n        "
    require(supply.count(cap) == 1, "unexpected selected-index cap")
    end = ") → RiemannHypothesis"
    return {
        "missing_cap": "(" + supply.replace(cap, "") + end,
        "changed_cap": "(" + supply.replace("δ ≤ 5 *", "δ ≤ 6 *") + end,
        "extra_nonnegativity": "(" + supply.replace("δ ≤ 5 *", "0 ≤ δ ∧ δ ≤ 5 *") + end,
        "price_before_datum": "(∀ (P : Parameters), ∃ (δ : ℝ), ∀ (D : Data P), "
            f"∃ (w : {PREFIX} D), "
            "δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget ∧ D.IndexLe w.y δ" + end,
        "family_after_local_prime": "(" + supply.replace("(D : Data P),", "(D : Data P) (p : ℕ),") + end,
        "extra_rh_premise": "RiemannHypothesis → (" + supply + end,
    }


def controls(supply):
    commands = [
        "import Lean",
        "import " + S34P + "Terminal",
        "def S34SelectedIndexLiteral : Prop := " + supply,
        "example : " + CONT + "M48SelectedIndexSupply = S34SelectedIndexLiteral := rfl",
        "open Lean in",
        "run_cmd Lean.logInfo \"" + HYPOTHESIS + "\"",
    ]
    for label, typ in negative_types(supply).items():
        name = "S34SelectedIndexWrong_" + label
        commands.extend([
            "def " + name + " : Prop := " + typ,
            "open Lean in",
            "run_cmd Lean.Elab.Command.liftTermElabM do",
            "  let actual ← Meta.inferType (mkConst `" + ROOT + ")",
            "  if ← Meta.isDefEq actual (mkConst `" + name + ") then",
            '    throwError "selected-index negative control accepted: ' + label + '"',
            '  Lean.logInfo "' + MARKER + label + '"',
        ])
    return "\n".join(commands) + "\n"


def main(stage, out):
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())),
            "selected-index output must be new or empty; preserve prior receipts")
    supply = statement()
    fixture_path = "verification/step4-pr333/expected/SelectedIndexSupplyExpected.lean"
    require(EXPECTED.read_bytes() == git("show", "HEAD:" + fixture_path),
            "working fixture differs from reviewed source")
    forbidden = [
        "Data.heightLe_volume_ratio_sq", "Data.integral_forms_long",
        "star_inequality", "eventually_primeError_le_rpow", CONT + "m49_exact_long_direct",
        CONT + "m49_remainder_eleven_half", CONT + "m49_quotient_receipt", CONT + "m49_paired_lower",
        CONT + "exists_m48_hybrid_normalization", S34P + "joint_aggregate_supply",
        "Data.short_forms", "Data.exists_family_covolumeSq_le",
        "Data.exists_indexDvd_Bmu_divisible", "Data.IsMarked.hasType_prod_markOperator_pow",
        "Data.m24_short_normalization_attributed",
    ]
    required = [CONT + "m48_exact_short_of_selected_index", S34P + "long_forms_independent",
                CONT + "trace_common_period", "Data.s3_heightLe_volume_ratio_sq_of_row_pos"]
    endpoints = [("selected_index_conditional", ROOT, "(" + supply + ") → RiemannHypothesis",
                  [PREFIX, DISPLACEMENT])]
    binding = interface_binding(identity()["head"])
    qualify("selected-index", stage, out, base=CARRIER_REVISION, modules={S34P + "Terminal": [ROOT]},
            endpoints=endpoints, dependencies=[(ROOT, required, forbidden)])
    probe = out / "SelectedIndexControls.lean"
    probe.write_text(controls(supply), encoding="utf-8")
    log = run(stage, out, "selected-index-controls", ["lake", "env", "lean", str(probe)])
    output = log.read_text()
    reported = [line.partition(MARKER)[2].strip() for line in output.splitlines() if MARKER in line]
    require(sorted(reported) == sorted(negative_types(supply)), "missing or duplicate negative controls")
    require(sum(line.strip().endswith(HYPOTHESIS) for line in output.splitlines()) == 1,
            "missing or duplicate exact hypothesis comparison")
    save(out / "selected-index.json", {
        **identity(), "scope": "CONDITIONAL_SELECTED_INDEX_TERMINAL_ONLY",
        "interface_source_baseline": BASE, "interface_binding": binding, "fixture_freeze": None,
        "expected_statement_provenance": "INDEPENDENT_LITERAL_ASSIGNMENT_RECONSTRUCTION",
        "expected_statement_predates_candidate": False, "expected_fixture_blob": EXPECTED_BLOB,
        "exact_hypothesis_checked": True, "negative_controls": list(negative_types(supply)),
        "control_source_sha256": sha256(probe), "control_log_sha256": sha256(log),
        "stock_receipt_sha256": sha256(out / "stock.json"),
        "alternate_receipt_sha256": sha256(out / "alternate.json"),
        "supplier_proved": False, "proof_authority": False, "scientific_admission": False,
    })


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("group", choices=["selected-index"])
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    main(args.stage.resolve(), args.out.resolve())

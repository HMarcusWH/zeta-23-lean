"""Replay the six frozen M21 roots after correcting the retained Filling universe."""

import argparse
import json
from pathlib import Path
import shutil
import sys

import replay_successor as replay


BASE = "92e89cf844f10d896bf284ccbe8a185a00a2dd16"
SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M21PreSpreadCandidates.lean"
SOURCE_BLOB = "5e254c366913c217e4d9d6b9c316ea7b9620cf98"
ROOTS = {
    "Data.m21_ramifying_kernel_loss": "Step4PR333Expected.ContinuationFilling.KernelLoss",
    "Data.m21_rowdim_pos_candidate": "Step4PR333Expected.ContinuationFilling.RowPos",
    "Filling.Fits.m21_bad_mass": "Step4PR333Expected.ContinuationPreSpread.BadMass",
    "Filling.Fits.m21_normalized_energy": "Step4PR333Expected.ContinuationPreSpread.NormalizedEnergy",
    "Filling.Fits.m21_normalized_gram": "Step4PR333Expected.ContinuationPreSpread.NormalizedGram",
    "Filling.Fits.m21_positive_range": "Step4PR333Expected.ContinuationPreSpread.PositiveRange",
}
EXPECTED_FREEZES = {
    "ContinuationFillingExpected": "b28fc826af9061360ac935b696128871b59fb9a8",
    "ContinuationPreSpreadExpected": "0f6a35830da2936bba45ea55bcd28d10caa9d587",
}
SELECT_SCOPE = replay.select_scope


def select_m21(candidates, extensions, intake, registry, epoch, scope):
    replay.require((epoch, scope) == ("compact", "continuation"), "wrong M21 source scope")
    roots, fragments, definitions = SELECT_SCOPE(candidates, extensions, intake, registry, epoch, scope)
    selected = [root for root in roots if root["file"] == SOURCE]
    replay.require(not fragments and not definitions and len(selected) == len(ROOTS)
                   and {record["root"]: record["expected"] for record in selected} == ROOTS,
                   "frozen M21 root selection differs")
    return selected, [], []


REVIEWED_SOURCES = {
    SOURCE: SOURCE_BLOB,
    "verification/step4-pr333/expected/ContinuationPreSpreadExpected.lean": "2d842fe3a7d81e5ff0eeec0a71d0f0d1a47f7c35",
    "verification/step4-pr333/replay_successor.py": "6ad83fabc16f007c5be452b53d2c78446905920f",
}
DIAGNOSTIC_PATHS = {
    "verification/step4-pr333/m21_filling_universe_diagnostic.py",
    ".github/workflows/step4-m21-filling-universe-diagnostic.yml",
}


def verify_actor():
    head = replay.revision("HEAD")
    parents = replay.git("rev-list", "--parents", "-n", "1", head).decode().split()
    replay.require(parents == [head, BASE], "diagnostic must directly succeed the reviewed source")
    diff = replay.git("diff", "--name-status", BASE, head).decode().splitlines()
    replay.require(set(diff) == {f"A\t{path}" for path in DIAGNOSTIC_PATHS},
                   "diagnostic must add only its dedicated runner and workflow")
    for path, blob in REVIEWED_SOURCES.items():
        replay.require(replay.revision(f"{head}:{path}") == blob, f"reviewed source differs: {path}")
    return head


def stage_receipt(stage, original, output):
    head = verify_actor()
    revision = replay.revision
    replay.require(replay.git("hash-object", "--", str(stage / SOURCE)).decode().strip() == SOURCE_BLOB,
                   "M21 compact stage source differs")

    read_json = lambda path: json.loads(path.read_text(encoding="utf-8"))
    prepared = read_json(original / "successor-inputs.json")
    replay.require(prepared["head"] == head and prepared["tree"] == revision("HEAD^{tree}")
                   and (prepared["epoch"], prepared["scope"], prepared["purpose"])
                   == ("compact", "continuation", "stock"), "wrong stock source receipt")
    frozen = lambda name: replay.frozen_json(replay.M39_HEAD, name)
    roots, _, _ = select_m21(
        frozen("CANDIDATES.json"), frozen("RESEARCH_EXTENSION_CONTRACTS.json"),
        frozen("M15_M22_INTAKE.json"), frozen("CONTRACTS.json"), "compact", "continuation",
    )
    fixtures = sorted({replay.expected_name(root) for root in roots})
    prepared["expected_type_sources"] = {name: prepared["expected_type_sources"][name] for name in fixtures}
    replay.require(prepared["expected_type_sources"] == EXPECTED_FREEZES,
                   "independent M21 fixture origins differ")
    fixture = stage / replay.expected_stage_path("ContinuationPreSpreadExpected")
    replay.require(replay.git("hash-object", "--", str(fixture)).decode().strip() ==
                   REVIEWED_SOURCES["verification/step4-pr333/expected/ContinuationPreSpreadExpected.lean"],
                   "repaired M21 stage fixture differs")
    inventory = original / "stage-inventory.json"
    replay.require(replay.tracked_inventory(stage) == read_json(inventory),
                   "compact stage changed after stock preparation")
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(inventory, output / inventory.name)
    replay.write_json(output / "successor-inputs.json", prepared)
    replay.write_json(output / "m21-diagnostic-selection.json", {
        "head": head, "base_scope": prepared["scope"], "selected_roots": sorted(ROOTS),
        "fixtures": fixtures, "expected_type_sources": EXPECTED_FREEZES,
        "candidate_source_blob": SOURCE_BLOB, "proof_authority": False,
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("verify", "prepare", "replay"))
    parser.add_argument("stage", type=Path, nargs="?")
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--original", type=Path)
    args = parser.parse_args()
    if args.mode == "verify":
        replay.require(args.stage is None and args.output is None and args.original is None,
                       "actor verification takes no stage arguments")
        print(verify_actor())
        return
    if args.stage is None or args.output is None:
        parser.error("stage and output are required")
    if args.mode == "prepare":
        if args.original is None:
            parser.error("--original is required for prepare")
        stage_receipt(args.stage.resolve(), args.original.resolve(), args.output.resolve())
        return
    replay.require(args.original is None, "the isolated receipt is already prepared")
    verify_actor()
    replay.select_scope = select_m21
    sys.argv = [sys.argv[0], "compact", str(args.stage), str(args.output), "replay"]
    replay.main()


if __name__ == "__main__":
    main()

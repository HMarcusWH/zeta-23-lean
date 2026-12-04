"""Authenticate the two stock diagnostic lanes and select the six frozen M21 roots."""

import argparse
import json
from pathlib import Path
import shutil
import sys

import replay_successor as replay


BASE = "a8506a06d0906849450634340eb3951c51b4b260"
SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M21PreSpreadCandidates.lean"
SOURCE_BLOB = "5e254c366913c217e4d9d6b9c316ea7b9620cf98"
ROOTS = {
    "Data.m21_ramifying_kernel_loss",
    "Data.m21_rowdim_pos_candidate",
    "Filling.Fits.m21_bad_mass",
    "Filling.Fits.m21_normalized_energy",
    "Filling.Fits.m21_normalized_gram",
    "Filling.Fits.m21_positive_range",
}
SELECT_SCOPE = replay.select_scope


def select_m21(candidates, extensions, intake, registry, epoch, scope):
    replay.require((epoch, scope) == ("compact", "continuation"), "wrong M21 source scope")
    roots, fragments, definitions = SELECT_SCOPE(candidates, extensions, intake, registry, epoch, scope)
    selected = [root for root in roots if root["file"] == SOURCE]
    replay.require(not fragments and not definitions and len(selected) == len(ROOTS)
                   and {record["root"] for record in selected} == ROOTS,
                   "frozen M21 root selection differs")
    return selected, [], []


REVIEWED_SOURCES = {
    SOURCE: SOURCE_BLOB,
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean":
        "9d337b2fc508fadc83e784622220b3b44d1800f4",
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean":
        "154a8eb0ba78647794be977414ed1876a87e7ba9",
    "verification/step4-pr333/replay_successor.py": "d3f5832a3f232000ab3d5293a3d8265b046670bd",
}
DIAGNOSTIC_PATHS = {
    "verification/step4-pr333/m21_m48_compact_diagnostic.py",
    ".github/workflows/step4-m21-m48-compact-followup.yml",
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
    inventory = original / "stage-inventory.json"
    replay.require(replay.tracked_inventory(stage) == read_json(inventory),
                   "compact stage changed after stock preparation")
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(inventory, output / inventory.name)
    replay.write_json(output / "successor-inputs.json", prepared)
    replay.write_json(output / "m21-diagnostic-selection.json", {
        "head": head, "base_scope": prepared["scope"], "selected_roots": sorted(ROOTS),
        "fixtures": fixtures, "candidate_source_blob": SOURCE_BLOB, "proof_authority": False,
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

"""Replay the six frozen M21 entries with the stock compact checker."""

import argparse
import json
from pathlib import Path
import shutil
import sys

import replay_successor as replay


BASE = "d9f9d395eb6d2353385aa119096407e3290e10ff"
SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M21PreSpreadCandidates.lean"
SOURCE_BLOB = "e53e23e0f8d4e4449b855d641b3170b7f57b3dd7"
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


def stage_receipt(stage, original, output):
    revision = replay.revision
    head = revision("HEAD")
    replay.require(replay.git("rev-list", "--parents", "-n", "1", head).decode().split() == [head, BASE],
                   "M21 diagnostic must directly succeed the reviewed source")
    replay.require(revision(f"{head}:{SOURCE}") == SOURCE_BLOB
                   and replay.git("hash-object", "--", str(stage / SOURCE)).decode().strip() == SOURCE_BLOB,
                   "M21 source differs")
    paths = set(replay.git("diff", "--name-only", BASE, head).decode().splitlines())
    replay.require(paths == {SOURCE, "verification/step4-pr333/m21_compact_diagnostic.py",
                             ".github/workflows/step4-m21-compact-qualification.yml"},
                   "M21 diagnostic has unrelated changes")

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
    parser.add_argument("mode", choices=("prepare", "replay"))
    parser.add_argument("stage", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--original", type=Path)
    args = parser.parse_args()
    if args.mode == "prepare":
        if args.original is None:
            parser.error("--original is required for prepare")
        stage_receipt(args.stage.resolve(), args.original.resolve(), args.output.resolve())
        return
    replay.require(args.original is None, "the isolated receipt is already prepared")
    replay.select_scope = select_m21
    sys.argv = [sys.argv[0], "compact", str(args.stage), str(args.output), "replay"]
    replay.main()


if __name__ == "__main__":
    main()

"""Provisional stock/rigid-type/axiom checks for the additive S1-N2 review.

This is not a dependency, independent-repeat, alternate-kernel or admission
receipt. Run only on a fresh stage made by qualify_s3_direct.sh at this head.
The driver itself was not executed in the authoring session (executor offline).
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from closure_successor import AXIOMS
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from qualify_shared import toolchain
from replay_successor import direct_elaboration_args, direct_elaboration_profile, tracked_inventory
from s3_execution import build_module, git, run

FREEZE = "69fe5e53c562881436290e76b350aaaac4eb74c7"
S1 = "Zeta23.Step4Compression.Weighted.S1."
MODULES = [
    S1 + "SupplierReductions",
    S1 + "PopulationPersistence",
    S1 + "FiniteHorizonExceptions",
    "Zeta23.Step4Compression.Common.FiniteWeightPersistence",
]
FIXTURES = ("SupplierExpected", "HelpersExpected", "SnapshotExpected")
ROOTS = [
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_mono_of_subset",
        "Verification.Step4.S1N2.IndependentHelperExpected.CountRichMonotone"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.Good.mono",
        "Verification.Step4.S1N2.IndependentHelperExpected.GoodMonotone"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.GeneralGood.mono",
        "Verification.Step4.S1N2.IndependentHelperExpected.GeneralGoodMonotone"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_good_mono",
        "Verification.Step4.S1N2.IndependentHelperExpected.CountRichGoodMonotone"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_good_supplier_of_null_sequence",
        "Verification.Step4.S1N2.IndependentExpected.NullSequenceToAll"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_good_supplier_null_sequence_of_all_exponents",
        "Verification.Step4.S1N2.IndependentExpected.AllToNullSequence"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_good_supplier_iff_null_sequence",
        "Verification.Step4.S1N2.IndependentExpected.AllNullEquivalence"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.exists_good_prime_twistsAvoid",
        "Verification.Step4.S1N2.IndependentHelperExpected.GoodPrimeTwistSelection"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.selected_prime_cofinal_supplier_of_countRich_good_supplier",
        "Verification.Step4.S1N2.IndependentExpected.AllToSelected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.selected_prime_cofinal_supplier_of_countRich_null_sequence",
        "Verification.Step4.S1N2.IndependentExpected.NullToSelected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.selected_prime_cofinal_above_of_countRich_good_above",
        "Verification.Step4.S1N2.IndependentHelperExpected.SelectedAbove"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.powerSavingCount_of_not_countRich",
        "Verification.Step4.S1N2.IndependentHelperExpected.PowerSavingFromNotCountRich"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_iff_not_powerSavingCount",
        "Verification.Step4.S1N2.IndependentExpected.CountRichNotPowerSaving"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.primeCountBelow_union_le",
        "Verification.Step4.S1N2.IndependentHelperExpected.PrimeCountUnion"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.powerSavingCount_union",
        "Verification.Step4.S1N2.IndependentHelperExpected.PowerSavingUnion"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_sdiff_of_powerSavingCount",
        "Verification.Step4.S1N2.IndependentExpected.CountRichDifference"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_good_twistsAvoid",
        "Verification.Step4.S1N2.IndependentExpected.GoodTwistPersistence"
    ],
    [
        "Zeta23.Step4Compression.Common.summable_indicator_of_bounded_persistent_snapshots",
        "Zeta23.Step4Compression.S1SnapshotExpected.persistentSnapshotWeightExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.mem_finitePrimeLabels",
        "Zeta23.Step4Compression.S1SnapshotExpected.finitePrimeLabelsMembershipExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.mem_energyBadSnapshot",
        "Zeta23.Step4Compression.S1SnapshotExpected.energySnapshotMembershipExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.eventually_energy_gt_of_not_good",
        "Zeta23.Step4Compression.S1SnapshotExpected.eventuallyEnergyGtOfNotGoodExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.summable_not_good_of_bounded_energy_snapshots",
        "Zeta23.Step4Compression.S1SnapshotExpected.summableNotGoodOfBoundedSnapshotsExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.massInf_good_of_summable_not_good",
        "Zeta23.Step4Compression.S1SnapshotExpected.massInfGoodOfSummableNotGoodExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.countRich_good_of_bounded_energy_snapshots",
        "Zeta23.Step4Compression.S1SnapshotExpected.countRichGoodOfBoundedSnapshotsExpected"
    ],
    [
        "Zeta23.Step4Compression.Weighted.S1.selected_good_of_bounded_energy_snapshots",
        "Zeta23.Step4Compression.S1SnapshotExpected.selectedGoodOfBoundedSnapshotsExpected"
    ]
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("receipts", type=Path, help="directory containing s3-source.json")
    args = parser.parse_args()
    stage, receipts = args.stage.resolve(), args.receipts.resolve()
    out = receipts / "s1-n2-successor"
    require(stage != out and stage not in out.parents, "receipts must be outside stage")
    out.mkdir(parents=True, exist_ok=True)
    require(not (out / "stock.json").exists(), "do not overwrite a previous receipt")
    head = git("rev-parse", "HEAD").decode().strip()
    tree = git("rev-parse", "HEAD^{tree}").decode().strip()
    git("merge-base", "--is-ancestor", FREEZE, head)
    original = json.loads((receipts / "s3-source.json").read_text())
    require(original["head"] == head, "stage is from a different source head")
    require(original["sources"] == tracked_inventory(stage), "staged source drift")
    require(not any((stage / ".lake/build").rglob("*.olean")), "fresh project stage required")
    require(len(ROOTS) == 25 and len({r for r, _ in ROOTS}) == 25, "root denominator")
    version = toolchain(stage, out)

    fixture_hashes = {}
    for name in FIXTURES:
        repo_path = f"verification/step4-pr333/s1-n2-successor/{name}.lean"
        data = git("show", f"{FREEZE}:{repo_path}")
        require(data == git("show", f"HEAD:{repo_path}"), "frozen fixture changed")
        rel = Path("Step4S1N2Expected") / (name + ".lean")
        dest = stage / rel
        require(not dest.exists(), "unexpected pre-existing fixture module")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        fixture_hashes[rel.as_posix()] = digest(dest)

    aggregate = S1 + "ReviewImportsS1N2"
    driver = stage / source_path(aggregate)
    require(not driver.exists(), "reserved temporary source already present")
    driver.write_text("".join(f"import {m}\n" for m in MODULES), encoding="utf-8")
    try:
        build_module(stage, out, aggregate)
    finally:
        driver.unlink()

    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    for name in FIXTURES:
        rel = Path("Step4S1N2Expected") / (name + ".lean")
        obj = stage / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(stage, out, "fixture-" + name, ["lake", "env", "lean",
            *direct_elaboration_args(rel.as_posix(), profile), "-o", str(obj), rel.as_posix()])

    imports = ["Lean", *MODULES, *("Step4S1N2Expected." + f for f in FIXTURES)]
    probe = out / "StockChecks.lean"
    source = "".join(f"import {m}\n" for m in imports)
    for root, expected in ROOTS:
        source += f"\nexample : {expected} := @{root}\n"
        source += challenge(root, expected)
        source += f"\nset_option pp.universes false\n#print axioms {root}\n"
    probe.write_text(source, encoding="utf-8")
    log_path = run(stage, out, "exact-types-and-axioms", ["lake", "env", "lean", str(probe)])
    log = log_path.read_text()
    require(log.count(MARKER) == len(ROOTS), "exact-type denominator mismatch")
    axioms = {root: parse_axiom_report(root, log) for root, _ in ROOTS}
    require(all(a is not None and set(a) <= AXIOMS for a in axioms.values()),
            "missing axiom report or unpermitted axiom")
    require(tracked_inventory(stage) == {**original["sources"], **fixture_hashes},
            "source changed during compilation")
    objects = {
        module: digest(stage / ".lake/build/lib/lean" / source_path(module).with_suffix(".olean"))
        for module in [*MODULES, *("Step4S1N2Expected." + f for f in FIXTURES)]
    }
    receipt = {
        "status": "PROVISIONAL_STOCK_TYPES_AND_AXIOMS_ONLY",
        "head": head, "tree": tree, "fixture_freeze": FREEZE,
        "compiler": version, "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
        "root_count": len(ROOTS), "roots": ROOTS, "axioms": axioms,
        "fixture_sha256": fixture_hashes, "object_sha256": objects,
        "probe_sha256": digest(probe), "log_sha256": digest(log_path),
        "dependency_closure_qualified": False, "independent_repeat_qualified": False,
        "alternate_kernel_qualified": False, "proof_acceptance": False,
        "canonical_admission": False,
    }
    (out / "stock.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"stock_checks": len(ROOTS), "proof_acceptance": False}))


if __name__ == "__main__":
    main()

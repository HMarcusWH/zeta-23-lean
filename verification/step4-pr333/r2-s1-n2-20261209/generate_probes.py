#!/usr/bin/env python3
"""Generate external R2-06 probes; generation is not proof qualification."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
VERIFY = HERE.parent
BASE = "89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4"
FREEZE = "c1a8d02bc15dc15968e4ea78fe5e67c8fc25d2f4"
FIXTURE_BLOB = "2042bf0d3b48a673540e2b198941b4c3b8f9549c"
HELPER_BLOB = "2748702ad9de848923cd8b43abadc6c05b2e52c8"
FIXTURE_MODULE = "Step4R2S1N2Expected"
EXPECTED_NS = "Verification.Step4.R2S1N2Expected."
S1 = "Zeta23.Step4Compression.Weighted.S1."
CHAR = S1 + "R2CharacterEnergyObstruction"
SNAP = S1 + "R2SnapshotObstruction"

PAIRS = [
    (CHAR + ".eventual_weighted_energy_growth_of_untwisted_zero",
     CHAR, EXPECTED_NS + "EventualEnergyGrowth"),
    (CHAR + ".not_good_of_untwisted_zero",
     CHAR, EXPECTED_NS + "NotGood"),
    (CHAR + ".good_subset_bad_of_untwisted_zero",
     CHAR, EXPECTED_NS + "GoodSubsetBad"),
    (CHAR + ".powerSaving_good_of_untwisted_zero",
     CHAR, EXPECTED_NS + "PowerSavingGood"),
    (SNAP + ".nongood_massInf_of_untwisted_zero",
     SNAP, EXPECTED_NS + "NongoodMassInf"),
    (SNAP + ".energyBadSnapshot_mass_tendsto_atTop_of_untwisted_zero",
     SNAP, EXPECTED_NS + "SnapshotMassDiverges"),
    (SNAP + ".no_bounded_energy_snapshots_of_untwisted_zero",
     SNAP, EXPECTED_NS + "NoBoundedSnapshots"),
]
COMPILER = {
    "lean_version": "4.35.0",
    "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    "mathlib_commit": "56a005855ea17e0b0958f73ec801ae140b0a1679",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    header = ("blob " + str(len(data)) + "\0").encode()
    return hashlib.sha1(header + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    require(not out.exists(), "output already exists")
    require(not out.is_relative_to(REPO), "output must be outside source")
    git("merge-base", "--is-ancestor", BASE, "HEAD")
    git("merge-base", "--is-ancestor", FREEZE, "HEAD")
    inputs = {}

    def read_bound(path, expected_blob=None, baseline=False):
        data = path.read_bytes()
        rel = path.relative_to(REPO).as_posix()
        require(git("show", "HEAD:" + rel) == data,
                "uncommitted source differs: " + rel)
        if expected_blob is not None:
            require(blob(data) == expected_blob, "Git blob differs: " + rel)
        if baseline:
            require(git("show", BASE + ":" + rel) == data,
                    "baseline helper dependency differs: " + rel)
        inputs[rel] = {
            "git_blob": blob(data), "sha256": sha256(data), "bytes": len(data)
        }
        return data

    roots_data = read_bound(HERE / "Roots.json")
    roots = json.loads(roots_data)
    require(roots.get("schema") == "R2_S1_N2_ROOTS_V1", "Roots schema differs")
    rows = roots.get("roots")
    require(isinstance(rows, list) and all(isinstance(r, dict) for r in rows),
            "invalid root records")
    actual = [(r.get("name"), r.get("module"), r.get("expected")) for r in rows]
    require(len(actual) == 7 and set(actual) == set(PAIRS),
            "root/module/expectation population differs")
    require(all(roots.get("compiler", {}).get(k) == v
                for k, v in COMPILER.items()), "declared epoch differs")
    fixture_info = {
        "path": "Expected.lean",
        "git_blob": FIXTURE_BLOB,
        "freeze_commit": FREEZE,
    }
    require(all(roots.get("fixture", {}).get(k) == v
                for k, v in fixture_info.items()), "fixture metadata differs")
    fixture = read_bound(HERE / "Expected.lean", FIXTURE_BLOB)
    fixture_rel = (HERE / "Expected.lean").relative_to(REPO).as_posix()
    require(git("show", FREEZE + ":" + fixture_rel) == fixture,
            "fixture freeze differs")
    for module in (CHAR, SNAP):
        read_bound(REPO / (module.replace(".", "/") + ".lean"))
    read_bound(Path(__file__).resolve())

    helper_path = VERIFY / "integration-20261209/analytic/checks.py"
    read_bound(helper_path, HELPER_BLOB, baseline=True)
    for name in ("closure_successor.py", "intake_successor.py", "m36_policy.py"):
        read_bound(VERIFY / name, baseline=True)
    spec = importlib.util.spec_from_file_location("r2_s1_n2_checks", helper_path)
    require(spec is not None and spec.loader is not None, "cannot load helper")
    checks = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checks)

    header = (
        "import Lean\n"
        f"import {FIXTURE_MODULE}\n"
        f"import {CHAR}\n"
        f"import {SNAP}\n"
        + checks.BINDER_HELPER + "\n"
    )
    exact = header + "\n".join(
        f"example : {expected} := @{name}\n"
        + checks.exact_probe(name, expected)
        + f"\nset_option pp.universes false\n#print axioms {name}\n"
        for name, _, expected in PAIRS
    )

    control_base = "import Lean\n" + checks.BINDER_HELPER + """
namespace R2S1N2Control
def Expected : Prop := ∀ P : Prop, P → P
def WrongProposition : Prop := ∀ P : Prop, P → False
def ExtraPremise : Prop := True → Expected
def ImplicitBinder : Prop := ∀ {P : Prop}, P → P
theorem actual (P : Prop) (h : P) : P := h
end R2S1N2Control
"""
    controls = {
        "PositiveControl.lean": ("Expected", None),
        "NegativeWrongProposition.lean":
            ("WrongProposition", checks.TYPE_FAILURE),
        "NegativeExtraPremise.lean":
            ("ExtraPremise", checks.TYPE_FAILURE),
        "NegativeImplicitBinder.lean":
            ("ImplicitBinder", checks.BINDER_FAILURE),
    }
    files = {
        FIXTURE_MODULE + ".lean": fixture,
        "ExactTypes.lean": exact.encode(),
    }
    for filename, (expected, _) in controls.items():
        text = control_base + checks.exact_probe(
            "R2S1N2Control.actual", "R2S1N2Control." + expected
        )
        if expected == "Expected":
            text += "\n#print axioms R2S1N2Control.actual\n"
        files[filename] = text.encode()

    manifest = {
        "schema": "R2_S1_N2_GENERATED_PROBES_V1",
        "status": "GENERATED_ONLY",
        "source_head": git("rev-parse", "HEAD").decode().strip(),
        "source_tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
        "fixture_freeze": FREEZE,
        "required_compiler_not_observed": COMPILER,
        "inputs": inputs,
        "outputs": {
            name: {"bytes": len(data), "sha256": sha256(data)}
            for name, data in files.items()
        },
        "negative_expected_diagnostics": {
            name: diagnostic
            for name, (_, diagnostic) in controls.items()
            if diagnostic is not None
        },
        "execution": {
            phase: "NOT_RUN" for phase in (
                "stock", "exact_types", "binders", "axioms", "controls",
                "closure", "repeat", "dependency_rebuild", "alternate"
            )
        },
        "proof_acceptance": False,
        "independent_supplier_admitted": False,
        "canonical_admission": False,
    }
    files["generation.json"] = (
        json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    ).encode()
    out.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        with (out / name).open("xb") as stream:
            stream.write(data)
    print("GENERATED_ONLY", out)


if __name__ == "__main__":
    main()

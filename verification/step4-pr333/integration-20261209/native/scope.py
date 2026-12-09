"""Frozen mandatory S5/S5.P coverage plus a separate cofactor support scope.

This selects executable roots, not admission. The versioned real-exponent
contract replaces the executable S5.04d root without changing its old record.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1]
sys.path.insert(0, str(VERIFY))
import replay_successor as replay

OWNERS = {"s5", "s5-prefix"}
REGISTRY_BLOB = "35e3a76164f898cb8fac8183827d52e953d46e92"
CANDIDATES_BLOB = "b03f0b74e7a2903e7cf2f03b680c3244828e7fe7"
CONTRACT_BLOB = "3d830d909064eb892e1b780503d6e8afe944f62b"
SUPPLEMENTAL_COMMIT = "ca5b813e02628feb66f314a4c0476f329a8dbbc0"
SUPPLEMENTAL_DIR = "verification/step4-pr333/supplemental/s5-prefix-cofactor-budget"
SUPPLEMENTAL_FILE = "Zeta23/Step4Compression/Native/S5Prefix/CofactorBudget.lean"
SUPPLEMENTAL_FIXTURE = SUPPLEMENTAL_DIR + "/S5PCofactorBudgetExpected.lean"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def select(registry, candidates, real_contract):
    require(registry["claim"] == real_contract["claim"] == "RH_OPEN", "claim firewall")
    units = {u["unit_id"]: u for u in registry["units"]
             if u["owner"] in OWNERS and u["support_release_required"] is True}
    require(len(units) == 46 and Counter(u["owner"] for u in units.values()) ==
            {"s5": 35, "s5-prefix": 11}, "mandatory unit denominator changed")
    require(all(u["role"] in {"SUPPORT_PROOF", "CONDITIONAL_PROOF", "REQUIRED_SOURCE_JOIN_PROOF"}
                and not u["optional_research"] for u in units.values()), "supplier/optional route entered scope")
    required = set(registry["support_acceptance"]["mandatory_all_units"])
    require(set(units) <= required, "mandatory acceptance list differs")
    rows = [dict(r) for r in candidates["units"] if r["unit_id"] in units]
    require(len(rows) == len({r["root"] for r in rows}) == 48, "mandatory root denominator changed")
    require({r["unit_id"] for r in rows} == set(units), "missing mandatory unit")
    require(Counter(r["epoch"] for r in rows) == {"native": 45, "generic": 3}, "host epoch routing differs")
    require(Counter(r["owner"] for r in rows) == {"s5": 36, "s5-prefix": 12}, "lane root denominator differs")
    require(all(r["proof_authority"] is False and r["owner"] == units[r["unit_id"]]["owner"]
                for r in rows), "candidate authority/owner differs")
    rows = replay.select_real_exponent_successor(rows, registry, real_contract)
    require(real_contract["legacy"]["root"] not in {r["root"] for r in rows}, "natural exponent selected")
    for r in rows:
        r["expected_file"] = replay.expected_name(r)
        r["role"] = units[r["unit_id"]]["role"]
    return sorted(rows, key=lambda r: r["root"])


def load(repo):
    data = {}
    for name, expected_blob in [("CONTRACTS", REGISTRY_BLOB), ("CANDIDATES", CANDIDATES_BLOB),
                                ("S504D_REAL_CONTRACT", CONTRACT_BLOB)]:
        raw = (repo / "verification/step4-pr333" / (name + ".json")).read_bytes()
        require(blob(raw) == expected_blob, f"frozen {name} bytes changed")
        data[name] = json.loads(raw)
    return select(data["CONTRACTS"], data["CANDIDATES"], data["S504D_REAL_CONTRACT"]), data


def supplemental():
    prefix = "Zeta23.Step4Compression.Native.S5Prefix."
    expected = "S5PCofactorBudgetExpected."
    # The literal expectations are authored separately in the preserved donor.
    return [{"unit_id": None, "owner": "s5-prefix", "epoch": "native", "role": "SUPPLEMENTAL_SUPPORT",
             "root": prefix + root, "expected": expected + target,
             "file": SUPPLEMENTAL_FILE, "expected_file": "S5PCofactorBudgetExpected",
             "proof_authority": False}
            for root, target in [
                ("prefixQuad_le_card_mul_prefixMaxAll_sq", "finiteCofactorBudget"),
                ("prefixQuad_le_card_mul_mertens_bound_sq", "mertensCofactorBudget"),
                ("prefixQuad_eq_zero_of_cofactorCutoff_le_one", "emptyCofactorBudget")]]


def s1_generic(data):
    """The one original S1 host root, separate from the S5/S5.P denominator."""
    rows = [dict(r) for r in data["CANDIDATES"]["units"] if r["unit_id"] == "S1.03"]
    require(len(rows) == 1, "S1 host root denominator differs")
    row = rows[0]
    require(row["epoch"] == "generic" and row["owner"] == "s1-n2" and
            row["root"] == "Zeta23.Step4Compression.Weighted.S1.countRich_not_subset_power_saving" and
            row["file"] == "Zeta23/Step4Compression/Weighted/S1/PopulationCounting.lean" and
            row["expected"] == "Step4PR333Expected.Generic.S103Select" and
            row["proof_authority"] is False, "S1 host root routing differs")
    unit = [u for u in data["CONTRACTS"]["units"] if u["unit_id"] == "S1.03"]
    require(len(unit) == 1 and unit[0]["role"] == "SUPPORT_PROOF" and
            unit[0]["support_release_required"] is True and not unit[0]["optional_research"],
            "S1 host contract differs")
    row["role"] = unit[0]["role"]
    row["expected_file"] = replay.expected_name(row)
    return rows

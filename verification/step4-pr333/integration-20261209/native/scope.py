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


# Reconstructed targets were committed separately before the candidates
# entered this branch. They have no standing in the original frozen registry.
RECOVERED_DIR = "verification/step4-pr333/integration-20261209/native/"
ARITHMETIC_AND_GEVREY_FREEZE = "efc2f694adbbf5ed6642710d295d9e7fa46f5c98"
RECOVERED_FIXTURES = {
    "LocalFiltersExpected": ("a532b26ab866acb7b32b97c3fb4e4dcc2c60c522",
                              "7399392e93b9e0ba1ca81ce6f48503503abab77f"),
    "RoughSquarefreeExpected": (ARITHMETIC_AND_GEVREY_FREEZE,
                                 "cabbf137a6a1e357efc56768191772540caac368"),
    "SeparationExpected": (ARITHMETIC_AND_GEVREY_FREEZE,
                            "2a3d17f20471a15d7f17e112839298a9ecee1d98"),
    "ConditionedExpected": (ARITHMETIC_AND_GEVREY_FREEZE,
                             "9bbc86b8f9a74eacd8b7aa1b0df11d03e733d9af"),
    "GevreyExpected": (ARITHMETIC_AND_GEVREY_FREEZE,
                        "7077519b1482cb1849f9a971c2f18be742f708f8"),
    "SignedComparisonExpected": ("a10c4c7da56781dac570005c34cd68e4671dfaf9",
                                  "2468bbfe231dcbaeeb2c53052d5b31654a72b367"),
}

RECOVERED_ROOTS = {
    "local-filters": (
        ("LocalFiltersExpected", "RoughSurvivor/RoughMoebiusConvolution.lean",
         "Step4.RoughMoebius", (
             "smooth_mul_moebius",
             "cutoff_divisor_identity",
         )),
        ("LocalFiltersExpected", "RoughSurvivor/RoughMoebiusConvolution.lean",
         "Zeta23.Step4Compression.Native.RoughSurvivor", (
             "roughMobius_eq_smooth_divisor_sum",
         )),
        ("LocalFiltersExpected", "SignedPair/SignedLocalFilter.lean",
         "Step4.SignedLocalFilter", (
             "chebyshev_abs_le_one",
             "three_moment_bound",
             "second_moment_cost",
             "sharp_three_nodes",
         )),
        ("RoughSquarefreeExpected", "RoughSurvivor/RoughSquarefree.lean",
         "Step4.RoughSquarefree", (
             "short_add_long",
             "short_eq_log_of_rough",
             "long_eq_neg_log_of_rough_squarefree_composite",
             "long_eq_zero_of_rough_prime",
             "weighted_long_decomposition",
         )),
        ("RoughSquarefreeExpected", "RoughSurvivor/SquareDivisorMask.lean",
         "Step4.RoughSquarefree", (
             "square_divisor_moebius_mask",
             "squarefree_product_moebius_mask",
         )),
        ("RoughSquarefreeExpected", "RoughSurvivor/WeightedPrimeBalance.lean",
         "Step4.RoughSquarefree", (
             "weighted_vonMangoldt_prime_and_proper_powers",
             "weighted_prime_rough_balance",
         )),
        ("SeparationExpected", "SignedPair/PrimeRatioSeparation.lean",
         "Step4.PrimeRatioSeparation", (
             "prime_pair_unique",
             "fraction_gap",
             "fraction_gap_of_denominators_le",
             "distinct_prime_pairs_gap",
         )),
        ("SeparationExpected", "SignedPair/SparseInteraction.lean",
         "Step4.SparseInteraction", (
             "sum_abs_products_le_degree_energy",
             "abs_masked_sum_le_degree_energy",
             "abs_weighted_masks_le_degree_energy",
         )),
        ("ConditionedExpected", "RoughSurvivor/ConditionedProduct.lean",
         "OPICA.Step4.ConditionedProduct", (
             "atom_mul_label",
             "atom_eq_baseMass_div_label",
             "family_reweight",
             "primes_recovered",
             "squarefree_rows_reweight",
         )),
        ("ConditionedExpected", "RoughSurvivor/NativeConditioned.lean",
         "OPICA.Step4.ConditionedProduct", (
             "native_rows",
             "native_survivor_charge",
         )),
    ),
    "gevrey-strip": (
        ("GevreyExpected", "Gevrey/GevreyStrip.lean",
         "Step4.GevreyStrip", (
             "norm_sin_le_exp_abs_im",
             "norm_cos_le_exp_abs_im",
             "norm_sinc_le_exp_abs_im",
             "norm_sinc_le_strip_min",
             "norm_scaled_sinc_le",
             "norm_scaled_sinc_le_strip_min",
             "norm_prefix_le",
             "norm_product_le_strip_half_pow",
             "norm_product_le_gevrey",
             "norm_densityTransform_le_gevrey",
         )),
        ("GevreyExpected", "Gevrey/GevreyFactorial.lean",
         "Step4.GevreyStrip", (
             "norm_densityTransform_le_factorial",
         )),
    ),
    "signed-comparison": (
        ("SignedComparisonExpected", "S5/NativeSignedComparison.lean",
         "Step4.NativeSignedComparison", (
             "displacement_eq_zero_of_cofinal_nonpositive",
             "no_right_zero_of_cofinal_nonpositive",
         )),
    ),
}


def recovered(scope):
    role = "CONDITIONAL_PROOF" if scope == "signed-comparison" else "SUPPLEMENTAL_SUPPORT"
    return [{"unit_id": None, "owner": scope, "epoch": "native", "role": role,
             "proof_authority": False, "file": "Zeta23/Step4Compression/Native/" + path,
             "root": namespace + "." + name, "expected": fixture + "." + name,
             "expected_file": fixture}
            for fixture, path, namespace, names in RECOVERED_ROOTS[scope] for name in names]

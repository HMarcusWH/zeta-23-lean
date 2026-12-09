"""Check assembled route declarations against the pre-assembly contracts."""
import argparse
import json
from pathlib import Path

from m36_policy import require
from qualify_paper import qualify
from s3_direct import git

BASE = "d9113866290e030b5445d1766d052cc77a712e1b"
REGISTRY = "verification/step4-pr333/CONTRACTS.json"
ARITH = "Zeta23Arithmetic.Research.Step4Compression."
WEIGHT = "Zeta23.Step4Compression.Weighted."
CONT = ARITH + "Continuation."
COMMON = ARITH + "Common."
S3 = ARITH + "S3."
S34P = ARITH + "S34Plus."
GWIN = "Zeta23.Step4Compression.Analytic.GWIN."
S34S = ARITH + "S34Slack."
GROUPS = {
    "weighted": {"s1-n2", "s2-calibration"},
    "spectral": {"s3"},
    "completion": {"s4", "s4q", "s34"},
    "covolume": {"s34plus"},
    "rebasing": {"s34slack"},
}
ROLES = {"OPEN_SUPPLIER_TARGET", "BLOCKED_REPLACEMENT", "TERMINAL_CANDIDATE", "OPEN_SOURCE_JOIN_TARGET"}
# These roots have the exact target shape and use the explicitly credited hybrid normalization.
# The independent exact-short branch still needs its own arithmetic supplier.
HYBRID = {
    "S34P.04": S34P + "short_family_covolume_via_hybrid",
    "S34P.08::exact": S34P + "prime_error_via_joint_covolume_hybrid",
    "I333.S34PLUS.T::exact": S34P + "riemannHypothesis_s34plus_joint_covolume_hybrid",
}
PRINCIPAL = "∀ β : ℝ, 1 / 2 < β → β < 1 → Zeta23Arithmetic.Principal.PrincipalWeightedUpper β"
STAR = "∀ {P : Parameters} {D : Data P}, D.m * D.remainder ≤ D.logB ^ 2 * D.budget"
PRIME_UPPER = ("∀ (P : Parameters) {ε : ℝ}, 0 < ε / 6 ∧ ε < 1 / 100 → "
               "Filter.Eventually (fun x : ℝ => primeError P.d P.N₀ x ≤ x ^ (8 * ε + (2 : ℝ)⁻¹ - 1)) Filter.atTop")
ENDGAME = COMMON + "EndgameDefinitions"
EXACT_ENOUGH = (S3 + "enough_forms_via_projected_coverage_direct_target", S3 + "Targets")
EXACT_SHORT = (S3 + "exists_family_covolumeSq_le_via_projected_coverage_direct_target", S3 + "DirectFamilyTarget")
# Some registered target names have no definition in the frozen revision. For their
# replacement roles use the independently available exact proposition at that revision.
REPLACEMENTS = {
    "S3.11::coverage-direct": EXACT_ENOUGH,
    "S3.11::coverage-isotypic": EXACT_ENOUGH,
    "S3.12::coverage-direct": EXACT_SHORT,
    "S3.12::coverage-isotypic": EXACT_SHORT,
    "S3.12::direct-enough": EXACT_SHORT,
    "S4.07": (STAR, ENDGAME),
    "S4.08": (PRIME_UPPER, ENDGAME),
    "S4.09": (PRINCIPAL, ENDGAME),
    "S4.Q09": (STAR, ENDGAME),
    "S34.11": (PRINCIPAL, ENDGAME),
    "S34.05": (PRINCIPAL, ENDGAME),
    "S34P.08::exact": (PRIME_UPPER, ENDGAME),
    "S34P.08::aggregate": (PRIME_UPPER, ENDGAME),
}
RH = ("RiemannHypothesis", "Zeta23.Step4Compression.Common.Displacement")


def module_of(path):
    return str(Path(path).with_suffix("")).replace("/", ".")


def specification(unit):
    key = unit["unit_id"]
    if unit["role"] == "OPEN_SOURCE_JOIN_TARGET":
        # These four joins have prose specifications. Compile them and inspect their
        # axioms without inventing retrospective frozen Lean statements for them.
        return None
    if key in REPLACEMENTS:
        return REPLACEMENTS[key]
    if unit["role"] == "TERMINAL_CANDIDATE":
        return RH
    return unit["target_definition"], module_of(unit["target_definition_file"])


def suite(group):
    reference = git("show", f"{BASE}:{REGISTRY}")
    require(git("show", f"HEAD:{REGISTRY}") == reference, "the contract registry differs from its freeze")
    units = [u for u in json.loads(reference)["units"] if u["role"] in ROLES and
             any(u["owner"] in owners for owners in GROUPS.values())]
    require(len({u["unit_id"] for u in units}) == len(units) == 54, "assembly role census changed")
    modules, endpoints = {}, []
    for unit in units:
        if unit["owner"] not in GROUPS[group]:
            continue
        root = HYBRID.get(unit["unit_id"], unit["planned_root"])
        module = module_of(unit["planned_file"])
        modules.setdefault(module, []).append(root)
        spec = specification(unit)
        if spec is not None:
            target, source_module = spec
            endpoints.append((root.rsplit(".", 1)[1], root, target, [source_module]))
    return modules, endpoints


HYBRID_TAG = CONT + "m50_tagged_supply_of_m48_hybrid"
POSITIVE_HEIGHT = "Data.s3_heightLe_volume_ratio_sq_of_row_pos"
DIRECT_COVERAGE = CONT + "m47_direct_spectral_supplier_candidate"
ISOTYPIC = "Data.m43_actual_isotypic_candidate"
SHARP = CONT + "m49_remainder_eleven_half_of_row_pos"
M51 = CONT + "m51_signed_selector_candidate"
MOMENT = "IsPolar.eventually_moment_le"
RETAINED_WINDOW = "IsPolar.exists_window_sub_mul_le"
GAMMA = GWIN + "exists_window_sub_mul_le_gamma"
OLD = ["Data.heightLe_volume_ratio_sq", "star_inequality", "eventually_primeError_le_rpow",
       CONT + "m49_remainder_eleven_half", CONT + "m49_quotient_receipt", CONT + "m49_paired_lower"]
S2_TERMINAL = WEIGHT + "S2.riemannHypothesis_s2_selected_prime_pointwise"
SUPPORT = {
    "weighted": {
        WEIGHT + "S2.Terminal": [S2_TERMINAL],
        WEIGHT + "S1.HybridPrimeTolerance": [WEIGHT + "fixed_prime_tolerance_via_m48_hybrid"],
        CONT + "M50RowPositiveRates": [CONT + name for name in (
            "m49_remainder_eleven_half_of_row_pos", "m50_tagged_rate_of_row_pos", "m50_wide_rates_of_row_pos",
            "m50_upper_at_epsilon_of_row_pos", "m50_parameter_tolerance_of_row_pos", "m50_allowed_tolerance_of_row_pos")],
    },
    "spectral": {S3 + "SourceMatch": [S3 + "spectral_coverage_of_isotypic"]},
    "completion": {
        CONT + "HybridCompletionSuppliers": [CONT + "shared_targets_via_m48_hybrid"],
        ARITH + "S34.JointCoverageCompletion": [ARITH + "S34.TaggedJointCompletion.jointReceipts"],
    },
    "rebasing": {
        S34S + "IndependentSupplier": [S34S + "parameter_balanced_via_m48_hybrid"],
        GWIN + "M51PolarWindow": [GWIN + "m51_original_signed_window"],
    },
    "covolume": {
        S34P + "IndependentSupplier": [S34P + "short_family_covolume_of_normalization",
                                      S34P + "prime_error_via_joint_covolume_of_short"],
        S34P + "Terminal": [S34P + "riemannHypothesis_s34plus_joint_covolume_of_normalization"],
    },
}


def dependency_checks(group, endpoints):
    terminals = [root for _, root, prop, _ in endpoints if prop == RH[0]]
    checks = []
    for root in terminals:
        if group == "weighted":
            required = [WEIGHT + "fixed_prime_tolerance_via_m48_hybrid", CONT + "m51_schedule_candidate",
                        MOMENT, SHARP, HYBRID_TAG, POSITIVE_HEIGHT]
            excluded = OLD + [RETAINED_WINDOW]
        elif group == "rebasing":
            retained = root.endswith("_retained")
            required = [RETAINED_WINDOW if retained else GAMMA, HYBRID_TAG, POSITIVE_HEIGHT]
            excluded = OLD + [GAMMA if retained else RETAINED_WINDOW]
        elif group == "spectral":
            base = S3 + "riemannHypothesis_s3_projected_coverage"
            if root == base + "_isotypic":
                required = [ISOTYPIC, S3 + "spectral_coverage_of_isotypic", S3 + "coverage_of_block_tail_count"]
                excluded = OLD + [DIRECT_COVERAGE]
            elif root == base:
                required = [DIRECT_COVERAGE, ARITH + "S34.exact_enough_of_source_spectral_coverage"]
                excluded = OLD + [ISOTYPIC]
            else:
                required = [CONT + "m47_direct_enough_supplier_candidate"]
                excluded = OLD + [ISOTYPIC]
        elif group == "completion":
            required = [HYBRID_TAG, POSITIVE_HEIGHT, M51]
            if root.startswith(ARITH + "S34."):
                required.extend([ARITH + "S34.joint_short_completion_receipt",
                                 ARITH + "S34.TaggedJointCompletion.jointReceipts"])
            excluded = OLD
        else:
            if root == HYBRID["I333.S34PLUS.T::exact"]:
                required = [S34P + "long_forms_independent", S34P + "short_family_covolume_via_hybrid",
                            CONT + "exists_m48_hybrid_normalization"]
                excluded = OLD + [S34P + "joint_aggregate_supply"]
            else:
                required = [S34P + "joint_covolume_receipt_exact", CONT + "shared_targets_via_m48_hybrid",
                            POSITIVE_HEIGHT]
                excluded = OLD + [S34P + "long_forms_independent"]
        checks.append((root, required, excluded))
    if group == "weighted":
        checks.append((SHARP, [POSITIVE_HEIGHT, CONT + "m49_forward_height", CONT + "m50_tagged_exact_budget"], OLD))
    if group == "rebasing":
        for name in ["independent_slack_or_balanced_supplier", "independent_slack_or_balanced_supplier_balanced_windows"]:
            checks.append((S34S + name, [HYBRID_TAG, POSITIVE_HEIGHT], OLD + [GAMMA, RETAINED_WINDOW]))
        checks.append((GWIN + "m51_original_signed_window", [MOMENT], [RETAINED_WINDOW, GAMMA]))
    if group == "covolume":
        root = S34P + "riemannHypothesis_s34plus_joint_covolume_of_normalization"
        checks.append((root, [S34P + "short_family_covolume_of_normalization", S34P + "long_forms_independent"],
                       OLD + [CONT + "exists_m48_hybrid_normalization", S34P + "joint_aggregate_supply"]))
    return checks


def configuration(group):
    modules, endpoints = suite(group)
    for module, roots in SUPPORT[group].items():
        modules.setdefault(module, []).extend(roots)
    if group == "weighted":
        endpoints.append(("s2_pointwise_terminal", S2_TERMINAL, RH[0], [RH[1]]))
    if group == "rebasing":
        endpoints.append(("m51_signed_window", GWIN + "m51_original_signed_window", COMMON + "SignedSelector", [ENDGAME]))
    if group == "covolume":
        normalization = f"(∀ (P : Parameters) (D : Data P), Nonempty ({CONT}M48Normalization D))"
        endpoints.append(("exact_conditional", S34P + "riemannHypothesis_s34plus_joint_covolume_of_normalization",
                          normalization + " → RiemannHypothesis", [CONT + "M48ShortWitnessData", RH[1]]))
    return modules, endpoints, dependency_checks(group, endpoints)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("group", choices=GROUPS)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    modules, endpoints, cuts = configuration(args.group)
    qualify(args.group, args.stage.resolve(), args.out.resolve(), base=BASE, modules=modules,
            endpoints=endpoints, dependencies=cuts)

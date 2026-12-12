"""Check assembled route declarations against the pre-assembly contracts."""
import argparse
import json
from pathlib import Path, PurePosixPath

from m36_policy import require
from qualify_paper import qualify
from s3_direct import FORBIDDEN as S3_DIRECT_FORBIDDEN, git

BASE = "d9113866290e030b5445d1766d052cc77a712e1b"
REGISTRY = "verification/step4-pr333/CONTRACTS.json"
ARITH = "Zeta23Arithmetic.Research.Step4Compression."
WEIGHT = "Zeta23.Step4Compression.Weighted."
CONT = ARITH + "Continuation."
COMMON = ARITH + "Common."
STEP4_COMMON = "Zeta23.Step4Compression.Common."
S3 = ARITH + "S3."
S34P = ARITH + "S34Plus."
GWIN = "Zeta23.Step4Compression.Analytic.GWIN."
PERRON = "Zeta23.Step4Compression.Analytic.Perron."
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
LAMBDA_SERIES = (
    "∀ (d M : ℕ) [Fact d.Prime] [NeZero M], d % 8 = 7 → M.Coprime d → ∀ {s : ℂ}, 1 < s.re → "
    "LSeries (fun n => (lambdaClass d M n : ℂ)) s = "
    "(1 / (s - 1)) / (Nat.totient M : ℂ) + logDerivMean d M s + 1 / (Nat.totient M : ℂ)"
)


def power_tail_statement(function):
    return (f"(∃ C : ℝ, 0 < C ∧ Filter.Eventually (fun x : ℝ => "
            f"|{function} x| ≤ C * x ^ (-α)) Filter.atTop)")


LINEAR_MARGIN = (
    "∀ {R S : ℝ → ℝ} {α : ℝ}, 1/12 < α → " + power_tail_statement("R") + " → " +
    power_tail_statement("S") + " → Filter.Eventually (fun T : ℝ => "
    "24*T ∈ Set.Icc T (T^2) ∧ ∀ A ∈ Set.Icc 0 (Real.exp T), "
    "|R (Real.exp (24*T)) - A*S (Real.exp (24*T))| ≤ Real.exp (-T)) Filter.atTop"
)

FAMILY_003 = (
    "(∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, "
    "(7/8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0)"
)
ACTUAL_LINEAR = (
    FAMILY_003 + " → ∀ (P : Parameters), Filter.Eventually (fun T : ℝ => "
    "24*T ∈ Set.Icc T (T^2) ∧ ∀ A ∈ Set.Icc 0 (Real.exp T), "
    "|primeError P.d P.N₀ (Real.exp (24*T)) - A*primeError P.d 1 (Real.exp (24*T))| ≤ "
    "Real.exp (-T)) Filter.atTop"
)

CLOSED_POPULATIONS = (
    FAMILY_003 + " → (∀ κ : ℝ, 9/8 ≤ κ → Zeta23.Step4Compression.Common.CountRich "
    "{d | Zeta23.Step4Compression.Weighted.S1.Good κ d}) ∧ "
    "(∀ β T : ℝ, 7/8 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes, "
    "Zeta23.OPICATerminal.Weighted.AllowedPrime d ∧ Zeta23.OPICATerminal.Weighted.TwistsAvoid d β T ∧ "
    "Filter.Eventually (fun x : ℝ => primeError (d : ℕ) 18480 x ≤ x ^ (β-1)) Filter.atTop)"
)

CANCELLED_POPULATIONS = (
    FAMILY_003 + " → (∀ d : Nat.Primes, Zeta23.OPICATerminal.Weighted.AllowedPrime d → "
    "∀ ρ : ℂ, 1/2 < ρ.re → Zeta23.OPICATerminal.Weighted.weightedResidue d ρ = 0) → "
    + WEIGHT + "S1.countRich_good_supplier_target ∧ "
    + WEIGHT + "S1.countRich_good_supplier_null_sequence_target ∧ "
    + WEIGHT + "S1.selected_prime_cofinal_supplier_target ∧ "
    + WEIGHT + "S2.selected_prime_pointwise_supplier_target"
)

RH = ("RiemannHypothesis", "Zeta23.Step4Compression.Common.Displacement")


def module_of(path):
    return PurePosixPath(path).with_suffix("").as_posix().replace("/", ".")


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
        CONT + "PrimeErrorDirichletSeries": [CONT + "lambdaClass_character_coefficient",
                                              CONT + "lambdaClass_character_series",
                                              CONT + "lambdaClass_series_pole_and_regular"],
        CONT + "CharacterZeroOccurrences": [CONT + name for name in (
            "norm_primeErrorOccurrenceWeight", "primeError_occurrences_at", "finite_entireL_zero_sites",
            "finite_primeError_occurrence_band", "primeError_zero_strip_of_seven_eighths", "primeError_eighth_of_character_zeros",
            "primeError_all_tolerances_of_character_formula")],
        CONT + "CharacterZeroBandCount": [CONT + name for name in (
            "primeError_occurrence_band_card_le_log", "summable_primeError_zero_residue_norm",
            "primeError_eighth_of_character_formula", "primeError_all_tolerances_of_character_line")],
        CONT + "PrimeErrorPerronZeros": [CONT + name for name in (
            "meromorphic_sub_simplePole_bigO", "primeErrorPerron_meromorphicAt", "primeErrorPerron_zero_residue",
            "primeErrorPerron_rectangle_eq_zero_sum")],
        CONT + "PrimeErrorResidueExhaustion": [CONT + name for name in (
            "primeErrorZero_is_site", "primeError_rectangle_occurrence_sum", "primeError_rectangle_residues_tendsto",
            "primeError_symmetric_one_inside", "primeError_symmetric_residues_tendsto")],
        CONT + "PrimeErrorRightLineComplex": [CONT + "logDerivMean_one_im_eq_zero", CONT + "primeError_complex_right_line"],
        CONT + "PrimeErrorGoodHeights": [CONT + "primeErrorPerron_good_heights"],
        CONT + "PrimeErrorClosedEndpoint": [CONT + name for name in (
            "primeError_centered_character_formula", "primeError_bound_of_character_locations",
            "populations_at_closed_eighth", "full_populations_of_character_critical_line")],
        CONT + "PrimeErrorResiduePopulation": [CONT + name for name in (
            "weightedResidue_zero_of_seven_eighths_lt", "full_populations_of_countRich_matching_orders",
            "powerSaving_matching_orders_at_untwisted_zero", "untwisted_nonvanishing_of_countRich_matching_orders")],
        CONT + "PrimeErrorResidueCancellation": [CONT + name for name in (
            "primeError_right_residue_subseries_eq_zero", "primeError_bound_of_weighted_residue_cancellation",
            "full_populations_of_weighted_residue_cancellation")],
        PERRON + "SimultaneousHeights": [PERRON + "simultaneous_heights_of_count"],
        PERRON + "SeparatedPartialFractions": [PERRON + "separated_partial_fraction", PERRON + "selected_ramp_horizontals"],
        PERRON + "CharacterSelectedHorizontals": [PERRON + "primitive_selected_horizontals", PERRON + "character_selected_horizontals"],
        CONT + "PrimeErrorSixteenthLine": [CONT + "primeErrorPerron_sixteenth_line"],
        PERRON + "ReflectedCharacterLine": [PERRON + name for name in (
            "arch_logDeriv_inner_strip", "primitive_raw_reflection", "primitive_sixteenth_line", "character_sixteenth_line")],
        PERRON + "RectangleSequence": [PERRON + "tendsto_rectangle_integral_of_height_sequence"],
        CONT + "BoundaryPrimePopulation": [CONT + "good_of_fixed_power_bound", CONT + "populations_of_fixed_power_bound"],
        CONT + "PrimeErrorContourShift": [CONT + "populations_of_seven_eighths"],
        CONT + "PrimitiveCharacterOrders": [CONT + name for name in (
            "primeEulerFactor_ne_zero", "order_entireL_eq_primitive", "inverse_primitive_zero_one_sub",
            "primeError_character_order_strip")],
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
        PERRON + "WeightedRightLine": [PERRON + "integrable_weighted_right_line", PERRON + "rightLine_eq_weighted_ramp"],
        PERRON + "CharacterRampLine": [PERRON + "zeta_logDeriv_gap_strip", PERRON + "character_logDeriv_gap_strip",
                                       PERRON + "character_ramp_line"],
        PERRON + "EulerRampCorrection": [PERRON + name for name in (
            "finite_twisted_euler_logDeriv_bound", "finite_euler_logDeriv_bound", "logDeriv_continuous_on_gap_line")],
        PERRON + "FiniteStripGrowth": [PERRON + "finite_strip_growth_on", PERRON + "finite_strip_growth"],
        PERRON + "RampHorizontals": [PERRON + "ramp_horizontal_le", PERRON + "ramp_horizontal_tendsto_zero"],
        CONT + "PrimeErrorRightLine": [CONT + "primeError_integrable_right", CONT + "primeError_right_line_finite_sum", CONT + "primeError_eq_right_line"],
        CONT + "PrimeErrorPerronRectangle": [CONT + name for name in (
            "primeErrorPerronNumerator_deriv", "primeErrorPerron_sub_double_residue_bigO",
            "primeErrorPerron_rectangle_eq_residue")],
        CONT + "PrimeErrorRampLines": [CONT + name for name in (
            "primeErrorPerronSeries_eq_character_average", "primeErrorPerronSeries_gap_strip",
            "primeErrorPerron_left_line", "primeErrorPerron_horizontal")],
        CONT + "PrimeErrorContourShift": [CONT + name for name in (
            "primeError_eq_left_line", "primeError_power_tail_of_seven_eighths", "linear_primeError_selector_of_seven_eighths",
            "quadratic_primeError_selector_of_seven_eighths")],
        PERRON + "GapPartialFractions": [PERRON + name for name in (
            "gap_log_derivative_le", "integrable_ramp_line", "ramp_integral_norm_le", "ramp_line_of_log_growth")],
        GWIN + "FixedPrimePowerMargin": [GWIN + "deterministic_linear_selector_abs_of_power_margin",
                                        GWIN + "fixed_pair_window_of_43_48_line"],
        GWIN + "FixedConductorTransfer": [GWIN + "oscillation_of_fixed_conductor_chebyshev",
                                          GWIN + "partial_sum_increments",
                                          GWIN + "fixed_conductor_chebyshev_of_vinogradov_korobov"],
        GWIN + "FixedConductorClasses": [GWIN + name for name in (
            "finite_class_count_vk", "sum_by_class", "log_le_count_vk", "prime_divisor_class_le_log",
            "legendre_weight_density", "weighted_ap_count_of_vk")],
        CONT + "FixedConductorQuadraticSelector": [CONT + name for name in (
            "stretched_tail_of_diagonal_oscillation", "primeError_stretched_of_fixed_conductor_count",
            "quadratic_primeError_selector_of_fixed_conductor_counts", "fixed_conductor_prime_count_of_ap",
            "quadratic_primeError_selector_of_ap_vk")],
        GWIN + "M51PolarWindow": [GWIN + "m51_original_signed_window"],
    },
    "covolume": {
        S34P + "IndependentSupplier": [S34P + "short_family_covolume_of_normalization",
                                      S34P + "prime_error_via_joint_covolume_of_short"],
        CONT + "M48ProjectedRank": [CONT + "projected_index_dvd_of_generator_exponents"],
        CONT + "M48ServedObstruction": [CONT + "m48_served_scalar_collision_over_budget_pow_forty_one"],
        STEP4_COMMON + "ValuationPivotMatrix": [STEP4_COMMON + name for name in (
            "exists_independent_integral_span", "integral_span_clearing_matrix", "exists_nonintegral_pivot_matrix")],
        CONT + "M48ServedClearance": ["Data." + name for name in (
            "hybrid_add_projected_clearance", "m48_clear_projected_row", "m48_clear_projected_span",
            "m48_projected_family_matrix", "m48_projected_index_of_rank", "m48_projected_index_of_tested_exponents",
            "m48_projected_family_pivots", "m48_projected_family_rank_matrix")] +
            [CONT + "m48_served_clearance_lower", CONT + "m48_served_rank_budget_necessary",
             CONT + "m48_served_uniform_rowdim_over_selected_budget"],
        CONT + "M48HybridNormalization": ["Data.m48_level_projected_index"],
        CONT + "M48SelectedPrefix": [CONT + "m48_selected_prefix_sharp", CONT + "m48_exact_short_of_selected_index",
            CONT + "m48_selected_index_of_exceptional_places", CONT + "m48_exact_short_of_exceptional_places",
            CONT + "m48_exact_short_of_served_places"],
        S34P + "Terminal": [S34P + "riemannHypothesis_s34plus_joint_covolume_of_normalization",
                            S34P + "riemannHypothesis_s34plus_joint_covolume_of_selected_index"],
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
                excluded = sorted(set(OLD) | S3_DIRECT_FORBIDDEN) + [DIRECT_COVERAGE]
            elif root == base:
                required = [DIRECT_COVERAGE, ARITH + "S34.exact_enough_of_source_spectral_coverage"]
                excluded = sorted(set(OLD) | S3_DIRECT_FORBIDDEN) + [ISOTYPIC]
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
        checks.extend([
            (CONT + "full_populations_of_countRich_matching_orders",
             [CONT + "primeError_bound_of_weighted_residue_cancellation",
              CONT + "population_of_countRich_fixedPrime_error"], OLD + [MOMENT, M51]),
            (CONT + "untwisted_nonvanishing_of_countRich_matching_orders",
             [CONT + "powerSaving_matching_orders_at_untwisted_zero"], OLD),
            (CONT + "full_populations_of_weighted_residue_cancellation",
             [CONT + "primeError_bound_of_weighted_residue_cancellation", CONT + "m50_population_targets"],
             OLD + [MOMENT, M51, CONT + "full_populations_of_character_critical_line"]),
            (CONT + "primeError_bound_of_weighted_residue_cancellation",
             [CONT + "primeError_right_residue_subseries_eq_zero", CONT + "primeError_centered_character_formula",
              CONT + "primeErrorPerron_sixteenth_line", PERRON + "boundary_bound_of_residues"],
             OLD + [CONT + "primeError_bound_of_character_locations"]),
            (CONT + "primeError_right_residue_subseries_eq_zero",
             [CONT + "primeError_occurrences_at", CONT + "summable_primeError_zero_residue_norm"], OLD),
            (CONT + "populations_at_closed_eighth",
             [CONT + "primeError_centered_character_formula", CONT + "primeError_complex_right_line",
              CONT + "primeErrorPerron_good_heights", CONT + "primeErrorPerron_sixteenth_line",
              CONT + "primeError_symmetric_residues_tendsto", CONT + "primeErrorPerron_rectangle_eq_zero_sum",
              PERRON + "tendsto_rectangle_integral_of_height_sequence", CONT + "populations_of_eighth_bound"],
             OLD + [MOMENT, M51]),
            (CONT + "primeErrorPerron_good_heights", [CONT + "primeError_occurrence_band_card_le_log",
                PERRON + "simultaneous_heights_of_count", "Zeta23.WeilEF.exists_far_point",
                PERRON + "character_selected_horizontals", PERRON + "selected_ramp_horizontals"], OLD),
            (CONT + "primeError_symmetric_residues_tendsto", [CONT + "primeError_rectangle_occurrence_sum",
                CONT + "summable_primeError_zero_residue_norm"], OLD),
            (CONT + "primeErrorPerron_rectangle_eq_zero_sum", [CONT + "primeErrorPerron_zero_residue",
                CONT + "primeErrorPerron_sub_double_residue_bigO"], OLD),
            (CONT + "populations_of_seven_eighths", [CONT + "populations_of_fixed_power_bound",
                CONT + "primeError_power_tail_of_seven_eighths"], OLD + [MOMENT]),
            (CONT + "summable_primeError_zero_residue_norm", [CONT + "primeError_occurrence_band_card_le_log"], OLD),
            (CONT + "primeError_occurrence_band_card_le_log", [CONT + "order_entireL_eq_primitive",
                "Zeta23.ThmE.localCountChi", "Zeta23.RvM.zeta_local_zero_count"], OLD),
            (CONT + "lambdaClass_series_pole_and_regular", [CONT + "lambdaClass_character_series",
                CONT + "lambdaClass_character_coefficient", "LSeriesHasSum_mul_vonMangoldt"], OLD),
            (CONT + "primeError_eighth_of_character_zeros", [CONT + "primeError_eighth_of_counted_formula",
                CONT + "norm_primeErrorOccurrenceWeight"], OLD),
            (CONT + "primeError_all_tolerances_of_character_formula",
                ["Zeta23.Step4Compression.Analytic.Perron.boundary_bound_of_residues"], OLD),
        ])
        checks.append((SHARP, [POSITIVE_HEIGHT, CONT + "m49_forward_height", CONT + "m50_tagged_exact_budget"], OLD))
    if group == "rebasing":
        checks.extend([
            (CONT + "linear_primeError_selector_of_seven_eighths",
             [CONT + "primeError_eq_left_line", CONT + "primeError_eq_right_line",
              CONT + "primeErrorPerron_rectangle_eq_residue", CONT + "primeErrorPerron_horizontal",
              CONT + "primeErrorPerron_left_line", "Zeta23.ThmE.L_logDeriv_partial_fraction",
              "Zeta23.WeilEF.zeta_logDeriv_partial_fraction",
              GWIN + "deterministic_linear_selector_abs_of_power_margin"], OLD + [MOMENT, M51]),
            (CONT + "quadratic_primeError_selector_of_fixed_conductor_counts",
             [CONT + "primeError_stretched_of_fixed_conductor_count", GWIN + "oscillation_of_fixed_conductor_chebyshev",
              GWIN + "partial_sum_increments", GWIN + "deterministic_quadratic_selector_abs",
              GWIN + "m51_original_signed_window"], OLD),
            (CONT + "quadratic_primeError_selector_of_ap_vk",
             [GWIN + "weighted_ap_count_of_vk", GWIN + "fixed_conductor_chebyshev_of_vinogradov_korobov",
              CONT + "quadratic_primeError_selector_of_fixed_conductor_counts"], OLD),
            (GWIN + "fixed_pair_window_of_43_48_line",
             [GWIN + "deterministic_linear_selector_abs_of_power_margin"], [RETAINED_WINDOW, GAMMA]),
        ])
        for name in ["independent_slack_or_balanced_supplier", "independent_slack_or_balanced_supplier_balanced_windows"]:
            checks.append((S34S + name, [HYBRID_TAG, POSITIVE_HEIGHT], OLD + [GAMMA, RETAINED_WINDOW]))
        checks.append((GWIN + "m51_original_signed_window", [MOMENT], [RETAINED_WINDOW, GAMMA]))
    if group == "covolume":
        no_old_index = [CONT + "exists_m48_hybrid_normalization", "Data.exists_indexDvd_Bmu_divisible",
                        "Data.IsMarked.hasType_prod_markOperator_pow", "Data.short_forms",
                        "Data.exists_family_covolumeSq_le", "Data.m24_short_normalization_attributed"]
        checks.extend([
            ("Data.m48_level_projected_index",
             ["Data.exists_indexDvd_fourierOp_pow", "Data.gaugeLe_Bmu_at_N", "IndexDvd.sup",
              "Data.m48_level_not_nonsplit"],
             no_old_index + ["Data.hybrid_short_index", CONT + "m48_retained_normalization_candidate",
                             CONT + "m48_attributed_normalization_candidate"]),
            (CONT + "m48_exact_short_of_served_places",
             ["Data.m48_level_projected_index", CONT + "m48_selected_index_of_exceptional_places",
              "Data.zero_index_of_unmarked_scale", "Data.projected_integral_of_unit_scale"],
             no_old_index + ["Data.hybrid_short_index", CONT + "m48_retained_normalization_candidate",
                             CONT + "m48_attributed_normalization_candidate"]),
            (CONT + "m48_exact_short_of_exceptional_places",
             [CONT + "m48_selected_index_of_exceptional_places", "Data.zero_index_of_unmarked_scale",
              "Data.isUnmarkedScalePrime_of_not_served", "Data.projected_integral_of_unit_scale",
              "Data.unit_index_of_integral_family"], no_old_index + ["Data.hybrid_short_index"]),
            ("Data.m48_projected_index_of_tested_exponents",
             [CONT + "projected_index_dvd_of_generator_exponents", "Data.m48_clear_projected_span"], no_old_index),
            ("Data.m48_clear_projected_row", ["Data.projected_integral_of_unmarked_scale"], no_old_index),
            (CONT + "m48_selected_prefix_sharp", ["Data.hybrid_short_norm", "Data.exists_hybrid_rational_scale",
             "Data.m47_exact_enough_candidate", CONT + "m48_tagged_basis_exists"], no_old_index),
            (S34P + "riemannHypothesis_s34plus_joint_covolume_of_selected_index",
             [CONT + "m48_exact_short_of_selected_index", S34P + "long_forms_independent"],
             OLD + [CONT + "exists_m48_hybrid_normalization", S34P + "joint_aggregate_supply"]),
        ])
        root = S34P + "riemannHypothesis_s34plus_joint_covolume_of_normalization"
        checks.append((root, [S34P + "short_family_covolume_of_normalization", S34P + "long_forms_independent"],
                       OLD + [CONT + "exists_m48_hybrid_normalization", S34P + "joint_aggregate_supply"]))
    if group == "covolume":
        checks.extend([
            ("Data.m48_projected_family_pivots", [STEP4_COMMON + "exists_nonintegral_pivot_matrix",
                                                   "Data.m48_clear_projected_row"],
             ["Data.exists_indexDvd_Bmu_divisible", "Data.short_forms"]),
            ("Data.m48_projected_family_rank_matrix", ["Data.m48_projected_family_pivots"],
             ["Data.exists_indexDvd_Bmu_divisible", "Data.short_forms"]),
        ])
    return checks


def configuration(group):
    modules, endpoints = suite(group)
    for module, roots in SUPPORT[group].items():
        modules.setdefault(module, []).extend(roots)
    if group == "weighted":
        endpoints.append(("cancelled_character_populations", CONT + "full_populations_of_weighted_residue_cancellation",
                          CANCELLED_POPULATIONS, [WEIGHT + "S1.Targets", WEIGHT + "S2.Targets"]))
        endpoints.append(("closed_character_populations", CONT + "populations_at_closed_eighth",
                          CLOSED_POPULATIONS, [WEIGHT + "S1.Targets"]))
        endpoints.append(("character_series", CONT + "lambdaClass_series_pole_and_regular",
                          LAMBDA_SERIES, [ENDGAME]))
        endpoints.append(("s2_pointwise_terminal", S2_TERMINAL, RH[0], [RH[1]]))
    if group == "rebasing":
        endpoints.append(("fixed_arithmetic_pair", CONT + "linear_primeError_selector_of_seven_eighths",
                          ACTUAL_LINEAR, [ENDGAME]))
        endpoints.append(("linear_margin", GWIN + "deterministic_linear_selector_abs_of_power_margin",
                          LINEAR_MARGIN, [GWIN + "FixedPrimeTail"]))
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
    cli.add_argument("--source-receipt", type=Path,
                     help="authenticated effective stage receipt for the weighted scope")
    args = cli.parse_args()
    modules, endpoints, cuts = configuration(args.group)
    qualify(args.group, args.stage.resolve(), args.out.resolve(), base=BASE, modules=modules,
            endpoints=endpoints, dependencies=cuts,
            source_receipt=args.source_receipt.resolve() if args.source_receipt else None)

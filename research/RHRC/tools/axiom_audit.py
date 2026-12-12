"""Kernel axiom audit for selected promoted Lean modules.

Resolves the Lake environment once. Re-elaborates each module in an isolated
Lean process (use --jobs 1 for a serial replay) and parses its
`#print axioms` output.  Fails if any printed declaration depends on an axiom
outside Lean's standard three (in particular `sorryAx` or a project axiom), if
elaboration fails, or if a module prints no axiom report at all.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")

# Require complete proof-authority receipts for the contact-calculus and
# post-287 promotion surfaces. A successful unrelated #print must not hide a
# missing promoted theorem report.
EXPECTED_REPORTS: dict[str, set[str]] = {
    "Zeta23/CCM/ReciprocalApertureConcavity.lean": {
        "Zeta23.CCM.reciprocalAperture_first_derivative",
        "Zeta23.CCM.reciprocalAperture_second_derivative",
        "Zeta23.CCM.reciprocalAperture_euler_chain",
        "Zeta23.CCM.reciprocalAperture_strictConcaveOn",
        "Zeta23.CCM.concave_on_Icc_ge_min_endpoints",
        "Zeta23.CCM.concave_family_ge_of_endpoint_ge",
        "Zeta23.CCM.evenRayleighBottom_ge_endpoint_min_of_reciprocal_concavity",
        "Zeta23.CCM.evenRayleighBottom_ge_endpoint_min_of_raw_reciprocal_concavity",
        "Zeta23.CCM.evenRayleighBottom_ge_endpoint_min_of_euler_curvature",
        "Zeta23.CCM.evenRayleighBottom_ge_endpoint_min_of_nativeEuler",
        "Zeta23.CCM.canonical_evenFixedEnergy_contDiffOn_two",
        "Zeta23.CCM.evenRayleighBottom_ge_endpoint_min_of_M66",
    },
    "Zeta23/CCM/GlobalBottomStrictEvenShiftedRay.lean": {
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_shift_lt_odd",
        "Zeta23.CCM.GlobalBottomResidualState.two_le_groundSuccessor",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_trial_eq_source_mul_shiftedRay",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_trial_source_ne_zero",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_shiftedRay_source_eq_one",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_shiftedRay_eigenmode",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_shiftedRay_ne_zero",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_shiftedRay_primeRemainder_budget",
        "Zeta23.CCM.GlobalBottomResidualState.evenStrict_shiftedRay_budget_pos",
    },
    "Zeta23/CCM/K2EvenBottomGluing.lean": {
        "Zeta23.CCM.k2EvenBottom_positive_of_interpolation_and_M51",
        "Zeta23.CCM.k2EvenBottom_positive_of_reciprocal_concavity_and_M51",
        "Zeta23.CCM.k2OddBottom_positive_of_finite_window",
        "Zeta23.CCM.k2EvenBottom_positive_of_raw_concavity_and_M51",
        "Zeta23.CCM.one_div_400_lt_primeFreeRadius_two",
        "Zeta23.CCM.k2EvenBottom_positive_of_M66_and_M51",
    },
    "Zeta23/CCM/K3BottomWindowRecord.lean": {
        "Zeta23.CCM.k3ParityBottom_positive_of_finite_window",
        "Zeta23.CCM.k3BothParityBottom_positive_of_finite_windows",
    },
    "Zeta23/CCM/FirstCrossingGeneratedStrictEvenFrontier.lean": {
        "Zeta23.CCM.GeneratedStrictEvenContact.firstOrder_is_fresh",
        "Zeta23.CCM.GeneratedStrictEvenContact.production_frontier",
        "Zeta23.CCM.GeneratedStrictEvenContact.firstVariation_eq_zero_of_inherited",
        "Zeta23.CCM.GeneratedStrictEvenContact.production_stationary_saturation",
        "Zeta23.CCM.GeneratedStrictEvenContact.completed_production_frontier",
        "Zeta23.CCM.GeneratedStrictEvenContact.inherited_completed_production_frontier",
        "Zeta23.CCM.GeneratedGlobalFirstCrossing.exists_generatedStrictEvenContact_of_evenStrict",
        "Zeta23.CCM.GeneratedStrictEvenContact.frontier",
        "Zeta23.CCM.GeneratedStrictEvenContact.sourceValue_pos",
        "Zeta23.CCM.GeneratedStrictEvenContact.stationary_saturation_frontier",
        "Zeta23.CCM.production_stationary_schur_curvature_eq_zero",
        "Zeta23.CCM.GeneratedStrictEvenContact.actual_stationary_curvature_eq_zero",
    },
    "Zeta23/RHRC/ContactCalculusContract.lean": {
        "Zeta23.CCM.canonicalFirstVariation_eq_physical",
        "Zeta23.CCM.canonicalFixedSecondEuler_eq_physical",
        "Zeta23.CCM.canonicalMixedFirstVariation_eq_physical",
        "Zeta23.CCM.GeneratedStrictEvenContact.actual_stationary_curvature_eq_zero",
        "Zeta23.CCM.GeneratedStrictEvenContact.production_stationary_saturation",
        "Zeta23.CCM.GeneratedStrictEvenContact.completed_production_frontier",
        "Zeta23.CCM.GeneratedStrictEvenContact.inherited_production_saturation",
        "Zeta23.CCM.GeneratedStrictEvenContact.inherited_completed_production_frontier",
    },
}


def missing_expected_reports(path: str, printed: set[str]) -> list[str]:
    return sorted(EXPECTED_REPORTS.get(Path(path).as_posix(), set()) - printed)


DEFAULT_MODULES = (
    "Zeta23/CCM/CanonicalPrimeRemainder.lean",
    "Zeta23/ExceptionalZero/CanonicalArithmeticCriterion.lean",
    # PR #247 — Million Dollar PR promoted stack.
    "Zeta23/CCM/GlobalParityBottomSpectrum.lean",
    "Zeta23/CCM/GlobalParityBottomSecular.lean",
    "Zeta23/CCM/GlobalParityBottomCrossParity.lean",
    "Zeta23/CCM/GlobalParityBottomIntertwining.lean",
    "Zeta23/CCM/GlobalParityBottomSourceMoment.lean",
    "Zeta23/CCM/GlobalFirstBadParityBottom.lean",
    "Zeta23/CCM/GlobalFirstBadParityBottomAlignment.lean",
    "Zeta23/CCM/GlobalParityBottomRetainedGeometry.lean",
    "Zeta23/CCM/GlobalParityBottomEvenStrictNormalForm.lean",
    "Zeta23/CCM/GlobalParityBottomOddStrictNormalForm.lean",
    "Zeta23/CCM/GlobalParityBottomReverseGroundTransfer.lean",
    "Zeta23/CCM/GlobalParityBottomTieNormalForm.lean",
    "Zeta23/CCM/GlobalParityBottomResidualState.lean",
    "Zeta23/CCM/GlobalParityBottomBranchPackage.lean",
    "Zeta23/CCM/GlobalParityBottomGroundTrial.lean",
    "Zeta23/CCM/GlobalParityBottomPrimeRemainder.lean",
    "Zeta23/CCM/GlobalParityBottomPrimeWeight.lean",
    "Zeta23/CCM/GlobalParityBottomArithmeticTarget.lean",
    "Zeta23/ExceptionalZero/GlobalParityBottomGeneratedState.lean",
    "Zeta23/ExceptionalZero/GlobalParityBottomTerminalTarget.lean",
    "Zeta23/ExceptionalZero/GlobalParityBottomArithmeticEquivalenceAudit.lean",
    "Zeta23/ExceptionalZero/GlobalParityBottomConditionalRH.lean",
)


def elaborate(path: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lean", path], cwd=REPO, capture_output=True, text=True)


def check_reports(path: str, proc: subprocess.CompletedProcess[str]) -> list[str]:
    output = proc.stdout + proc.stderr
    errors: list[str] = []
    if proc.returncode != 0:
        errors.append(f"{path}: elaboration failed (exit {proc.returncode})\n{output}")
        return errors
    reports = REPORT.findall(output)
    clean = NO_AXIOMS.findall(output)
    if not reports and not clean:
        errors.append(f"{path}: no #print axioms report found")
    printed = {name for name, _ in reports} | set(clean)
    missing = missing_expected_reports(path, printed)
    if missing:
        errors.append(f"{path}: missing mandatory #print axioms reports: {missing}")
    for name, axioms in reports:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        extra = sorted(used - STANDARD)
        if extra:
            errors.append(f"{path}: {name} depends on non-standard axioms {extra}")
        else:
            print(f"  {name}: {sorted(used)}")
    for name in clean:
        print(f"  {name}: []")
    return errors


def audit_modules(modules: list[str], jobs: int) -> int:
    """Run inside this checkout's Lake environment, never sharing evidence across invocations."""
    errors: list[str] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # Share only exact duplicate path arguments within this invocation. Print every
        # requested report in argument order, regardless of worker completion order.
        futures = {path: pool.submit(elaborate, path) for path in dict.fromkeys(modules)}
        for module in modules:
            print(f"axiom audit: {module}", flush=True)
            try:
                proc = futures[module].result()
            except OSError as exc:
                errors.append(f"{module}: unable to start Lean: {exc}")
                continue
            errors.extend(check_reports(module, proc))
    if errors:
        print("RHRC AXIOM AUDIT: FAIL")
        for error in errors:
            print(" -", error)
        return 1
    print("RHRC AXIOM AUDIT: PASS")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args(argv[1:])
    # Keep Lake-provided PATH, LEAN_PATH and package overrides inside the child
    # process. Do not serialize the runner's environment to a log or disk.
    return subprocess.run([
        "lake", "env", sys.executable, "-B", "-c",
        "import sys; from research.RHRC.tools.axiom_audit import audit_modules; "
        "sys.exit(audit_modules(sys.argv[2:], int(sys.argv[1])))",
        str(args.jobs), *(args.modules or DEFAULT_MODULES),
    ], cwd=REPO).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv))

"""Generate raw S2 comparison probes; generation is not proof qualification.

Use a fresh authenticated compact stage (Lean 4.35.0, Mathlib 56a00585...).
Example: python3 generate_probes.py --out /tmp/s2-probes --stage /tmp/s2-stage
The optional stage copy contains only the aliased expected-source files.
Compile genuine dependencies and these fixtures in that stage before running
any probe. A negative probe passes its control only when it exits nonzero and
reports 'M27 exact elaborated type mismatch', never for a missing import.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from intake_successor import challenge

S2 = "Zeta23.Step4Compression.Weighted.S2."
CONT = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
FIXTURES = {
    "ExpectedTypes.lean": ("Step4S2ConsequencesExpected", "5e8c4b7239e0c428a2f4a4517aee9669f8ca300588bc08cdd849fff6976f439c"),
    "CofinalViolationsExpected.lean": ("Step4S2ViolationsExpected", "249a7c9fc8952d519c405cf5543580250c96fa55268e1541ee61a881f0272017"),
    "SupportExpected.lean": ("Step4S2SupportExpected", "179ffcdf9848fe9b5c01fae1c2aa9ad9a5d6fee1feeffbe72051d20cda251906"),
    "SelectedCancellationExpected.lean": ("Step4S2CancellationExpected", "79c5ebd228653ddf2ee724a21a19919df842e43989c3dab5260a0b20feede7e0"),
    "SelectedCancellationCoreExpected.lean": ("Step4S2CancellationCoreExpected", "b56b61475ac133e884f2d7c803f8afdbf13fff0d18ddbc1eb9b42b91658d022b"),
    "ClosedEighthExpected.lean": ("Step4S2ClosedEighthExpected", "766667ae2ac41a7d5c17f0d88f1cddf2750e81eb4b5320b22752cceee3567a38"),
    "PowerControlsExpected.lean": ("Step4S2PowerControlsExpected", "6feac1ecbd4cba224a3538ebdd005ff8b98b7f97d54d5b23a6f3c96291b053fb"),
}
GROUPS = {
    "Support": ([S2 + "SelectedPrimeLandau", "Step4S2SupportExpected"], [
        (S2 + "entireL_ne_zero_of_selected_prime_upper", "Step4S2SupportExpected.S201"),
        (S2 + "rh_of_selected_prime_pointwise_supplier", "Step4S2SupportExpected.S202"),
    ]),
    "Consequences": ([S2 + "SelectedPrimeConsequences", "Step4S2ConsequencesExpected", "Step4S2ViolationsExpected"], [
        (S2 + "weightedResidue_ne_zero_of_untwisted_zero", "Step4S2ConsequencesExpected.UntwistedResidue"),
        (S2 + "weightedResidue_eq_zero_of_selected_prime_upper", "Step4S2ConsequencesExpected.ResidueVanishes"),
        (S2 + "untwisted_nonvanishing_of_selected_prime_upper", "Step4S2ConsequencesExpected.FiniteHeightNonvanishing"),
        (S2 + "untwisted_nonvanishing_of_selected_prime_pointwise_supplier", "Step4S2ConsequencesExpected.SupplierNonvanishing"),
        (S2 + "cofinal_primeError_violations_of_untwisted_zero", "Step4S2ViolationsExpected.CofinalViolations"),
    ]),
    "Necessity": ([S2 + "SelectedPrimeResidueNecessity", "Step4S2CancellationCoreExpected"], [
        (S2 + "selected_residue_cancellation_of_pointwise_supplier", "Step4S2CancellationCoreExpected.Necessity"),
    ]),
    "Criterion": ([S2 + "SelectedPrimeResidueCriterion", "Step4S2CancellationExpected"], [
        (S2 + "selected_prime_pointwise_supplier_of_residue_cancellation", "Step4S2CancellationExpected.Sufficiency"),
        (S2 + "selected_prime_pointwise_supplier_iff_residue_cancellation", "Step4S2CancellationExpected.Equivalence"),
    ]),
    "ClosedEighth": ([CONT + "PrimeErrorClosedEndpoint", "Step4S2ClosedEighthExpected"], [
        (CONT + "primeError_bound_of_character_locations", "Step4S2ClosedEighthExpected.GeneralLocationBound"),
        (CONT + "populations_at_closed_eighth", "Step4S2ClosedEighthExpected.ClosedEighthPopulations"),
    ]),
    "PowerControls": ([S2 + "PowerControls", "Step4S2PowerControlsExpected"], [
        (S2 + "eventual_power_coefficient_one_iff", "Step4S2PowerControlsExpected.CoefficientOne"),
        (S2 + "moving_horizon_parameter_does_not_fix", "Step4S2PowerControlsExpected.MovingParameter"),
    ]),
}
NEGATIVE = {
    "WrongExponent": ("SelectedPrimeLandau", "entireL_ne_zero_of_selected_prime_upper", """∀ (d : Nat.Primes) (β : ℝ) (ρ : ℂ), AllowedPrime d →
  1 / 2 < β → β < 1 → ρ ∈ Zeta23.zetaZeroConfig.carrier → β < ρ.re →
  TwistsAvoid d β |ρ.im| →
  (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 2)) → False"""),
    "MissingAvoidance": ("SelectedPrimeLandau", "entireL_ne_zero_of_selected_prime_upper", """∀ (d : Nat.Primes) (β : ℝ) (ρ : ℂ), AllowedPrime d →
  1 / 2 < β → β < 1 → ρ ∈ Zeta23.zetaZeroConfig.carrier → β < ρ.re →
  (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) → False"""),
    "MovingPrime": ("SelectedPrimeLandau", "rh_of_selected_prime_pointwise_supplier", """(∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
  ∀ᶠ x : ℝ in atTop, ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
    primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) → RiemannHypothesis"""),
    "ReversedViolation": ("SelectedPrimeConsequences", "cofinal_primeError_violations_of_untwisted_zero", """∀ (d : Nat.Primes) (β T : ℝ), AllowedPrime d → 1 / 2 < β → 0 ≤ T →
  TwistsAvoid d β T → ∀ (χ : DirichletCharacter ℂ 18480) {ρ : ℂ},
    entireL χ ρ = 0 → β < ρ.re → |ρ.im| ≤ T →
    ∀ B : ℝ, ∃ x : ℝ, B ≤ x ∧
      primeError (d : ℕ) 18480 x < x ^ (β - 1)"""),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_identical_or_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_bytes() != data:
        raise RuntimeError(f"refusing to replace different file: {path}")
    path.write_bytes(data)
    return digest(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--stage", type=Path)
    args = parser.parse_args()
    manifest = {
        "schema": "S2_RAW_PROBE_SOURCE_V1",
        "base_head": "35de178dbbca5700ec884f368ec7849075a296fe",
        "test_status": "NOT_RUN",
        "stock_checks": 0,
        "dependency_closure": "NOT_RUN",
        "alternate_kernel": "NOT_RUN",
        "proof_acceptance": False,
        "fixtures": {},
        "probes": {},
    }
    for filename, (alias, expected_sha) in FIXTURES.items():
        data = (HERE / filename).read_bytes()
        if digest(data) != expected_sha:
            raise RuntimeError(f"frozen fixture differs: {filename}")
        target = alias + ".lean"
        write_identical_or_new(args.out / target, data)
        if args.stage is not None:
            write_identical_or_new(args.stage / target, data)
        manifest["fixtures"][target] = {"source": filename, "sha256": expected_sha}
    for name, (imports, rows) in GROUPS.items():
        text = "import Lean\n" + "".join("import " + m + "\n" for m in imports) + "\n"
        for root, expected in rows:
            text += f"example : {expected} := @{root}\n" + challenge(root, expected)
            text += f"#print axioms {root}\n\n"
        if name == "ClosedEighth":
            text += f"example : {CONT}SevenEighthsNonvanishing = Step4S2ClosedEighthExpected.Family003Nonvanishing := rfl\n"
            text += f"example : Step4S2ClosedEighthExpected.RestrictedSelectedPrime := fun hNV => ({CONT}populations_at_closed_eighth hNV).2\n"
        path = args.out / ("Check" + name + ".lean")
        sha = write_identical_or_new(path, text.encode())
        manifest["probes"][path.name] = {"sha256": sha, "roots": [r for r, _ in rows], "expected_exit": 0, "status": "NOT_RUN"}
    for name, (module, short, expr) in NEGATIVE.items():
        root = S2 + short
        expected = "S2NegativeExpected." + name
        text = "import Lean\nimport " + S2 + module + "\n\n"
        text += "open Zeta23.OPICATerminal.Weighted Filter DirichletCharacter\nnoncomputable section\n\n"
        text += f"def {expected} : Prop :=\n  " + expr.replace("\n", "\n  ") + "\n\n"
        text += challenge(root, expected) + "\n"
        path = args.out / ("Negative" + name + ".lean")
        sha = write_identical_or_new(path, text.encode())
        manifest["probes"][path.name] = {"sha256": sha, "root": root, "expected_exit": "nonzero", "required_rejection_marker": "M27 exact elaborated type mismatch", "status": "NOT_RUN"}
    data = (json.dumps(manifest, indent=2) + "\n").encode()
    write_identical_or_new(args.out / "probe-source-manifest.json", data)
    print(json.dumps({"output": str(args.out), "test_status": "NOT_RUN", "proof_acceptance": False}))


if __name__ == "__main__":
    main()

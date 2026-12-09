#!/usr/bin/env python3
"""R2-02 exact finite models and lexical source controls.

No result here is Lean proof acceptance, a dependency-closure check, or an
instantiation of the actual arithmetic Data carrier. The logarithm comparison
is explicitly numerical. All checks remain active under Python -O.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import traceback

BASELINE = "89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4"
TRANSFER = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexTransfer.lean"
EXAMPLES = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexExamples.lean"
OBSTRUCTION = "Zeta23/Step4Compression/Common/PhysicalIndexObstruction.lean"
FIXTURE_DIR = "verification/step4-pr333/r2-b051-b052/expected"
FIXTURES = (f"{FIXTURE_DIR}/PhysicalTransferExpected.lean",
            f"{FIXTURE_DIR}/PhysicalIndexObstructionExpected.lean")


def check(ok: bool, message: str) -> None:
    if not ok:
        raise AssertionError(message)


def det(matrix: list[list[int | Q]]) -> Q:
    """Exact Gaussian elimination, including det(empty)=1."""
    n = len(matrix)
    check(all(len(row) == n for row in matrix), "matrix must be square")
    a = [[Q(x) for x in row] for row in matrix]
    answer = Q(1)
    for k in range(n):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return Q(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            answer *= -1
        value = a[k][k]
        answer *= value
        for i in range(k + 1, n):
            ratio = a[i][k] / value
            for j in range(k + 1, n):
                a[i][j] -= ratio * a[k][j]
            a[i][k] = Q(0)
    return answer


def combine(matrix: list[list[int]], rows: list[list[Q]]) -> list[list[Q]]:
    n = len(rows)
    check(len(matrix) == n and all(len(row) == n for row in matrix), "family/matrix mismatch")
    width = len(rows[0]) if rows else 0
    check(all(len(row) == width for row in rows), "row widths differ")
    return [[sum((Q(matrix[i][j]) * rows[j][k] for j in range(n)), Q(0))
             for k in range(width)] for i in range(n)]


def integral(x: Q, p: int) -> bool:
    # All callers below use specified primes 2 or 3.
    return x.denominator % p != 0


def cleared(rows: list[list[Q]], p: int) -> bool:
    return all(integral(x, p) for row in rows for x in row)


def depth(row: list[Q], p: int, bound: int) -> int:
    for e in range(bound + 1):
        if all(integral(p ** e * x, p) for x in row):
            return e
    raise AssertionError("finite search bound did not clear the row")


def lattice_depth(vector: list[Q], powers: list[int], indices: list[int], p: int) -> int:
    """Ignored coordinates model addition of the coordinate-projection kernel."""
    check(len(vector) == len(powers), "lattice/vector dimensions differ")
    return depth([vector[i] / p ** powers[i] for i in indices], p, max(powers, default=0))


def scaled_map() -> dict:
    x, y = Q(1), Q(1, 2)
    check(x.denominator == 1 and not integral(y, 2), "integral input must have a nonintegral image")
    check(depth([y], 2, 1) == 1, "half-scaled singleton has depth one")
    check(all(not integral(u * y, 2) for u in (-1, 1)), "both integer unit determinants must fail")
    check(cleared(combine([[2]], [[y]]), 2), "determinant 2 must clear")
    return {"column_type_model": "identity with cost zero", "scale": "1/2",
            "least_singleton_exponent": 1, "integer_units_exhausted": [-1, 1]}


def repeated_and_dependent() -> dict:
    p, e = 3, 2
    a = [[p ** e, 0], [-1, 1]]
    repeated = [[Q(1, p ** e)], [Q(1, p ** e)]]
    independent_mod_field = [[Q(1, p ** e), Q(0)], [Q(1, p ** e), Q(1)]]
    check(det(a) == p ** e, "one shared denominator factor must suffice")
    check(cleared(combine(a, repeated), p), "repeated family not cleared")
    check(cleared(combine(a, independent_mod_field), p), "quotient-dependent family not cleared")
    check(det(independent_mod_field) != 0, "second family must be field-independent")
    check(det(a) < p ** (2 * e), "separate per-row charge must overcount")
    return {"prime": p, "depth": e, "clearing_determinant": str(det(a)),
            "family_length": 2, "quotient_generators": 1, "second_family_field_independent": True}


def empty_and_integral() -> dict:
    check(det([]) == 1 and combine([], []) == [], "empty determinant/family convention failed")
    check(depth([], 2, 0) == 0, "empty depth must be zero")
    identity, rows = [[1, 0], [0, 1]], [[Q(1), Q(2)], [Q(1), Q(2)]]
    check(det(identity) == 1 and cleared(combine(identity, rows), 2), "integral family identity failed")
    return {"empty_determinant": "1", "empty_depth": 0, "integral_family_determinant": "1"}


def independent_directions() -> dict:
    p, e = 2, 2
    rows = [[Q(1, p ** e), Q(0)], [Q(0), Q(1, p ** e)]]
    a = [[p ** e, 0], [0, p ** e]]
    check(det(a) == p ** (2 * e) and cleared(combine(a, rows), p), "two-direction certificate failed")
    # Exhaust residues for one coefficient row; this is not an unbounded matrix search.
    residues = [(x, y) for x in range(p ** e) for y in range(p ** e)
                if all(integral(z, p) for z in combine([[x, y], [0, 0]], rows)[0])]
    check(residues == [(0, 0)], "clearing coefficients must vanish modulo p^e")
    b = [[1, 2], [3, 5]]
    check(det([[p ** e * x for x in row] for row in b]) == p ** (2 * e) * det(b),
          "determinant scaling identity failed")
    return {"prime": p, "per_direction_depth": e, "optimal_total_exponent": 2 * e,
            "coefficient_residues_examined": p ** (2 * e),
            "scope": "Exact coefficient-residue exhaustion and determinant identity control."}


def singular_matrix() -> dict:
    a, rows = [[1, -1], [0, 0]], [[Q(1, 2)], [Q(1, 2)]]
    check(cleared(combine(a, rows), 2) and det(a) == 0, "singular clearing control failed")
    def divides(d: int, z: int) -> bool:
        return z == 0 if d == 0 else z % d == 0
    check(not divides(0, 2 ** 3), "zero determinant must not divide nonzero p^k")
    check(divides(0, 0), "zero divisor target is vacuous for the nonempty zero matrix")
    check(Q(1, 2 ** 3) > 0, "positive determinant norm lower bound excludes zero")
    return {"singular_clearing_exists": True, "accepted_for_nonzero_price": False,
            "zero_bound_warning": "IndexDvd with target divisor zero gives no useful finite price."}


def place_and_twist() -> dict:
    y = Q(1, 2)
    check(not integral(y, 2) and integral(y, 3), "place mismatch control failed")
    check(integral(Q(1), 2) and not integral(Q(1) / 2, 2), "changed map must affect integrality")
    return {"row": "1/2", "integral_at_3": True, "integral_at_2": False,
            "twist_model": "identity versus multiplication by 1/2",
            "scope": "Model only; no claim that these maps are actual allowed Data.MFoldTwist values."}


def average_obstruction() -> dict:
    exponents, projected_rank = [0, 0, 9], 1
    total = sum(exponents)
    average = Q(total, len(exponents)) * projected_rank
    row = [Q(1, 2 ** exponents[-1])]
    minimum = depth(row, 2, exponents[-1])
    check(minimum == 9 and minimum > average, "quotient may retain the costly direction")
    check(not cleared([[2 ** int(average) * row[0]]], 2), "averaged exponent must fail to clear")
    check(minimum <= total, "full column cost should remain sufficient in this example")
    return {"column_exponents": exponents, "column_total": total, "projected_rank": projected_rank,
            "rank_times_average": str(average), "physical_minimum": minimum,
            "conclusion": "Column average times projected rank is not a valid general upper bound."}


def kernel_saturation() -> dict:
    vector, powers, p = [Q(1), Q(1)], [1, 4], 2
    raw = lattice_depth(vector, powers, [0, 1], p)
    saturated = lattice_depth(vector, powers, [0], p)
    physical = depth([vector[0] / p], p, max(powers))
    check((raw, saturated, physical) == (4, 1, 1), "kernel saturation must remove irrelevant source depth")
    kernel = [Q(0), Q(1)]
    check(lattice_depth(kernel, powers, [0, 1], p) == 4, "raw kernel-vector depth changed")
    check(lattice_depth(kernel, powers, [0], p) == 0, "kernel vector must have saturated depth zero")
    return {"source_diagonal_exponents": powers, "physical_map": "(x,y) -> x/2",
            "raw_depth": raw, "kernel_saturated_depth": saturated, "physical_minimum": physical,
            "pure_kernel_saturated_depth": 0}


def certificate_not_minimum() -> dict:
    vector, powers, p = [Q(1), Q(1)], [3, 7], 2
    raw = lattice_depth(vector, powers, [0, 1], p)
    saturated = lattice_depth(vector, powers, [0], p)
    physical_row = [vector[0] / p]
    physical = depth(physical_row, p, max(powers))
    check((raw, saturated, physical) == (7, 3, 1), "source certificate can exceed physical minimum")
    check(integral(Q(p ** powers[0], p), p), "good source lattice must map integrally")
    check(cleared([[p ** saturated * physical_row[0]]], p), "source depth still must clear")
    check(saturated > physical, "source depth must not be relabelled minimum physical depth")
    return {"source_diagonal_exponents": powers, "physical_map": "(x,y) -> x/2",
            "raw_depth": raw, "least_saturated_source_depth": saturated,
            "minimum_physical_depth": physical, "source_depth_is_only_an_upper_bound": True}


def clipped_exponents() -> dict:
    rows, tested, uniform = [[Q(1, 2)], [Q(1, 4)], [Q(3)]], [3, 2, 0], 2
    clipped = [min(v, uniform) for v in tested]
    check(all(cleared([[2 ** v * x for x in row]], 2) for v, row in zip(tested, rows)),
          "tested exponents must each clear")
    check(cleared([[2 ** uniform * x for x in row] for row in rows], 2), "uniform bound must clear")
    check(all(cleared([[2 ** v * x for x in row]], 2) for v, row in zip(clipped, rows)),
          "minimum of valid exponents must clear")
    check(clipped == [2, 2, 0], "clipping changed")
    return {"tested": tested, "uniform": uniform, "clipped": clipped,
            "scope": "Exact row-level clipping control; quotient extraction remains a separate theorem."}


def ramification_conversion() -> dict:
    power, ramification = 6, 3
    converted = Q(power, ramification)
    check(converted == 2, "normalized valuation divides by ramification")
    check(Q(1, 2 ** power) != Q(1, 2 ** int(converted)), "missing ramification must change norm")
    return {"normalization_hypothesis": "|pi| = p^(-1/e)", "uniformizer_exponent": power,
            "ramification_index": ramification, "rational_prime_exponent": str(converted),
            "scope": "Exact symbolic normalization control; no actual algebraic place constructed."}


def logarithmic_price() -> dict:
    p, e = 535919, 3
    price, norm = e * math.log(p), float(Q(1, p ** e))
    check(math.isclose(math.exp(-price), norm, rel_tol=2e-14), "correct log price must match norm")
    check(math.exp(-e) > norm, "omitting log p must give false lower norm bound")
    return {"prime": p, "exponent": e, "correct_price": price, "determinant_norm": norm,
            "wrong_price": e, "wrong_exponential": math.exp(-e),
            "scope": "Floating-point diagnostic only, not a certified logarithmic inequality."}


def uncomment(text: str) -> str:
    """Remove nested block/line comments for lexical checks, not a Lean parser."""
    output, nesting, i = [], 0, 0
    while i < len(text):
        pair = text[i:i + 2]
        if nesting:
            if pair == "/-":
                nesting, i = nesting + 1, i + 2
            elif pair == "-/":
                nesting, i = nesting - 1, i + 2
            else:
                output.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif pair == "/-":
            nesting, i = 1, i + 2
            output.append(" ")
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            output.append(text[i])
            i += 1
    check(nesting == 0, "unterminated block comment encountered")
    return "".join(output)


def source_controls(repo: Path) -> list[dict]:
    paths = (TRANSFER, EXAMPLES, OBSTRUCTION) + FIXTURES
    clean = {path: uncomment((repo / path).read_text(encoding="utf-8")) for path in paths}
    for path in (TRANSFER, EXAMPLES, OBSTRUCTION):
        check(re.search(r"\b(sorry|admit|axiom)\b", clean[path]) is None,
              f"proof placeholder/declaration token in {path}")
        for forbidden in ("exists_indexDvd_Bmu_divisible", "hybrid_short_index", "Data.short_forms"):
            check(forbidden not in clean[path], f"forbidden direct supplier {forbidden} in {path}")
    for fragment in ("Data.integralColumns.map", "D.ramifiedColumns.subtype.restrictScalars embValRing",
                     "D.projectedPoincare", "D.Θ", "K ⊔ f.ker", "D.jetCeil p", "Nat.find", "Real.log"):
        check(fragment in clean[TRANSFER], f"missing literal bridge ingredient: {fragment}")
    check("∃ v : Fin n → ℕ" in clean[TRANSFER] and "∀ (ϑ : D.MFoldTwist)" in clean[TRANSFER],
          "twist-uniform family exponent binders not present")
    modules = [path[:-5].replace("/", ".") for path in (TRANSFER, EXAMPLES, OBSTRUCTION)]
    for path in FIXTURES:
        imports = re.findall(r"^\s*import\s+(\S+)", clean[path], flags=re.MULTILINE)
        check(not any(module in imports for module in modules), f"candidate imported by fixture {path}")
    return [
        {"name": "source_direct_token_boundary", "kind": "SOURCE_STATIC_CONTROL", "status": "PASS",
         "scope": "New-file lexical scan only; no transitive dependency or axiom analysis."},
        {"name": "source_physical_carrier_presence", "kind": "SOURCE_STATIC_CONTROL", "status": "PASS",
         "scope": "Literal carrier/depth/price tokens present, not type equality or proof."},
        {"name": "fixture_import_separation", "kind": "SOURCE_STATIC_CONTROL", "status": "PASS",
         "scope": "Direct candidate imports absent; ancestry and exact types require independent checks."},
    ]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--out", type=Path, help="write JSON here instead of stdout")
    args = parser.parse_args()
    controls = [
        ("scaled_map_nonintegrality", scaled_map),
        ("repeated_and_quotient_dependent_families", repeated_and_dependent),
        ("empty_and_integral_families", empty_and_integral),
        ("independent_nonintegral_directions", independent_directions),
        ("singular_determinant_rejected", singular_matrix),
        ("place_and_model_twist_mismatch", place_and_twist),
        ("sharp_quotient_average_obstruction", average_obstruction),
        ("kernel_saturation_improves_source_depth", kernel_saturation),
        ("source_depth_can_exceed_physical_minimum", certificate_not_minimum),
        ("tested_exponent_clipping", clipped_exponents),
        ("ramification_normalization", ramification_conversion),
        ("logarithmic_prime_price", logarithmic_price),
    ]
    results = []
    for name, function in controls:
        kind = "NUMERICAL_CONTROL" if function is logarithmic_price else "EXACT_FINITE_CONTROL"
        try:
            results.append({"name": name, "kind": kind, "status": "PASS", "details": function()})
        except Exception as exc:
            results.append({"name": name, "kind": kind, "status": "FAIL", "error": str(exc),
                            "traceback": traceback.format_exc()})
    try:
        results.extend(source_controls(args.repo))
    except Exception as exc:
        results.append({"name": "source_controls", "kind": "SOURCE_STATIC_CONTROL", "status": "FAIL",
                        "error": str(exc), "traceback": traceback.format_exc()})
    bindings = []
    for relative in (TRANSFER, EXAMPLES, OBSTRUCTION) + FIXTURES:
        path = args.repo / relative
        if path.is_file():
            data = path.read_bytes()
            bindings.append({"path": relative, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
    failed = [item["name"] for item in results if item["status"] != "PASS"]
    receipt = {
        "schema": "r2-b051-b052-controls-v1", "status": "FAIL" if failed else "PASS_CONTROLS_ONLY",
        "baseline_reference": BASELINE, "git_authentication": "NOT_PERFORMED",
        "python": sys.version, "optimized_mode": bool(sys.flags.optimize),
        "controls_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_bindings": bindings, "results": results, "failed_controls": failed,
        "counts": {kind: sum(item["kind"] == kind for item in results)
                   for kind in ("EXACT_FINITE_CONTROL", "NUMERICAL_CONTROL", "SOURCE_STATIC_CONTROL")},
        "proof_acceptance": False, "independent_supplier_admitted": False,
        "qualification": {phase: "NOT_RUN" for phase in ("lean_compilation", "literal_type_comparison",
                                                       "axiom_check", "dependency_closure",
                                                       "repeat", "alternate_checker")},
    }
    encoded = json.dumps(receipt, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(encoded, encoding="utf-8")
    else:
        sys.stdout.write(encoded)
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())

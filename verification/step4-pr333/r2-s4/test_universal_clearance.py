#!/usr/bin/env python3
"""Finite exact-arithmetic controls for the R2-04 sharpness construction.

These are mathematical boundary and countermodel controls, not Lean type,
axiom, closure, alternate-kernel or actual projected-row arithmetic evidence.
All comparisons use integers/Fractions; no floating-point logarithm is used.
Run with both `python -B` and `python -O -B`.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import permutations, product
import json
import sys
import unittest


def determinant(a: list[list[int]]) -> int:
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("a square matrix is required")
    result = 0
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = -1 if inversions % 2 else 1
        for i, j in enumerate(perm):
            term *= a[i][j]
        result += term
    return result


def identity(n: int) -> list[list[int]]:
    return [[int(i == j) for j in range(n)] for i in range(n)]


def diagonal(values: list[int]) -> list[list[int]]:
    return [[a if i == j else 0 for j in range(len(values))] for i, a in enumerate(values)]


def matmul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    if not a:
        return []
    n = len(b)
    if any(len(row) != n for row in a):
        raise ValueError("incompatible matrix dimensions")
    width = len(b[0]) if b else 0
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(width)]
            for i in range(len(a))]


def valuation(a: int, p: int) -> int | None:
    if p not in (2, 3, 5):
        raise ValueError("controls use only the explicit primes 2, 3, 5")
    if a == 0:
        return None  # infinity
    a = abs(a)
    value = 0
    while a % p == 0:
        a //= p
        value += 1
    return value


def norm(a: int, p: int) -> Fraction:
    value = valuation(a, p)
    return Fraction(0) if value is None else Fraction(1, p**value)


def clear_columns(a: list[list[int]], p: int, depths: tuple[int, ...]) -> bool:
    return all(a[i][j] % p**depths[j] == 0 for i in range(len(a)) for j in range(len(a)))


class SharpnessControls(unittest.TestCase):
    def test_empty_matrix_and_zero_layers(self):
        self.assertEqual(determinant([]), 1)
        self.assertEqual(norm(determinant([]), 2), 1)
        self.assertTrue(clear_columns([], 2, ()))
        self.assertEqual(sum(()), sum(0 for _ in range(0)))

    def test_zero_depth_and_non_diagonal_unit(self):
        a = [[0, 1], [1, 0]]
        self.assertTrue(clear_columns(a, 2, (0, 0)))
        self.assertEqual(determinant(a), -1)
        self.assertEqual(norm(determinant(a), 2), 1)

    def test_variable_depth_non_diagonal_attainment(self):
        for p in (2, 3, 5):
            depths = (1, 2)
            c = [[1, 1], [1, 2]]
            a = matmul(c, diagonal([p**h for h in depths]))
            self.assertTrue(clear_columns(a, p, depths))
            self.assertEqual(determinant(a), p**sum(depths))
            self.assertEqual(norm(determinant(a), p), Fraction(1, p**sum(depths)))

    def test_exhaustive_arbitrary_non_diagonal_matrices(self):
        # All 6,561 matrices from this fixed entry set, not just generated
        # diagonal products. Every matrix satisfying clearance is checked.
        values = (-8, -4, -2, -1, 0, 1, 2, 4, 8)
        p, depths, eligible = 2, (1, 2), 0
        for entries in product(values, repeat=4):
            a = [list(entries[:2]), list(entries[2:])]
            if not clear_columns(a, p, depths):
                continue
            eligible += 1
            det = determinant(a)
            self.assertEqual(det % p**sum(depths), 0)
            self.assertLessEqual(norm(det, p), Fraction(1, p**sum(depths)))
        self.assertEqual(eligible, 1225)

    def test_cancellation_and_singularity_do_not_improve_price(self):
        p, depths = 2, (2, 3)
        d = diagonal([p**h for h in depths])
        cancel = matmul([[1, 1], [1, 3]], d)
        singular = matmul([[1, 1], [1, 1]], d)
        self.assertEqual(valuation(determinant(cancel), p), sum(depths) + 1)
        self.assertEqual(determinant(singular), 0)
        self.assertEqual(norm(determinant(singular), p), 0)
        self.assertLess(norm(determinant(singular), p), Fraction(1, p**100))

    def test_budget_boundary_is_exact(self):
        for p in (2, 3, 5):
            depths = (0, 2, 4)
            a = diagonal([p**h for h in depths])
            actual = norm(determinant(a), p)
            # B = k log p gives exp(-B) = p^-k, evaluated exactly.
            self.assertLess(actual, Fraction(1, p**(sum(depths) - 1)))
            self.assertEqual(actual, Fraction(1, p**sum(depths)))
            self.assertGreater(actual, Fraction(1, p**(sum(depths) + 1)))

    def test_repeated_dependent_and_zero_rows(self):
        p, depths, n = 3, (1, 2), 5
        c = [[1, 0], [1, 1], [0, 0]]
        y = identity(2) + c
        u, u_inv = identity(n), identity(n)
        for i, row in enumerate(c, start=2):
            for j, entry in enumerate(row):
                u[i][j], u_inv[i][j] = -entry, entry
        reduced = identity(2) + [[0, 0] for _ in range(3)]
        self.assertEqual(matmul(u, y), reduced)
        self.assertEqual(matmul(u, u_inv), identity(n))
        self.assertEqual(determinant(u), 1)
        d = diagonal([p**h for h in depths] + [1] * (n - 2))
        a = matmul(d, u)
        self.assertEqual(matmul(a, y), [[p, 0], [0, p**2], [0, 0], [0, 0], [0, 0]])
        self.assertEqual(determinant(a), p**sum(depths))
        self.assertEqual(valuation(determinant(a), p), sum(depths))
        # The two true directions are paid; the five caller rows are kept.
        self.assertNotEqual(sum(depths), len(y) * max(depths))

    def test_all_small_layer_profiles(self):
        tested = 0
        for rank in range(5):
            for depths in product(range(5), repeat=rank):
                for upper in (max(depths, default=0), 6):
                    layers = [sum(k < h for h in depths) for k in range(upper)]
                    self.assertEqual(sum(depths), sum(layers))
                tested += 1
        self.assertEqual(tested, 781)

    def test_rank_and_maximum_depth_are_insufficient(self):
        uniform, concentrated = (4, 4, 4), (4, 0, 0)
        self.assertEqual(len(uniform), len(concentrated))
        self.assertEqual(max(uniform), max(concentrated))
        self.assertEqual(sum(uniform), 12)
        self.assertEqual(sum(concentrated), 4)
        for p in (2, 3, 5):
            worst = diagonal([p**h for h in uniform])
            self.assertEqual(valuation(determinant(worst), p), 12)
            self.assertLess(norm(determinant(worst), p), Fraction(1, p**4))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SharpnessControls)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({
        "scope": "finite_exact_integer_boundary_controls_only",
        "python_optimized": bool(sys.flags.optimize),
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "success": result.wasSuccessful(),
        "arbitrary_matrix_domain": {"dimension": 2, "enumerated": 6561, "eligible": 1225},
        "depth_profiles": 781,
        "proof_acceptance": False,
        "actual_m48_arithmetic_evidence": False,
        "lean_negative_controls": False,
    }, sort_keys=True))
    sys.exit(0 if result.wasSuccessful() else 1)

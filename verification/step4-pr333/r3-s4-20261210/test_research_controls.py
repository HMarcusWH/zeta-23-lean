#!/usr/bin/env python3
"""Finite diagnostics for R3 S4, not Lean proofs or actual Data instances.

Exact rational controls test the new floor/ceiling credit bound, the residual
price after affordable rescaling, and the distinctions needed by the actual
translation proof. Negative cases show why field invertibility alone is not
local integrality and why common source kernels do not remove translate cost.
unittest assertions remain active under Python -O.
"""

from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, isqrt
import json
import unittest


COUNTS = {"rounding_profiles": 0, "aggregate_profiles": 0,
          "residual_profiles": 0, "translated_vectors": 0,
          "joint_source_tuples": 0}


def vp(x, p=2):
    x = Q(x)
    if not x:
        return None
    n, d = abs(x.numerator), x.denominator
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e


def integral(v, p=2):
    return all(x == 0 or vp(x, p) >= 0 for x in v)


def depth(v, p=2):
    return max([0] + [-vp(x, p) for x in v if x])


def smul(a, v):
    return tuple(Q(a) * x for x in v)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def swap(v):
    return v[1], v[0]


class ResearchControls(unittest.TestCase):
    def test_rounding_credit_cap(self):
        for loss, gain, collision, m in product(
                [Q(i, 4) for i in range(17)],
                [Q(i, 3) for i in range(-9, 19)],
                [Q(i, 5) for i in range(11)], range(5)):
            retained = floor(3 * loss - gain)
            unmarked = ceil(m * collision + loss - gain)
            hybrid = min(retained, unmarked)
            credit = retained - hybrid
            self.assertGreaterEqual(credit, 0)
            self.assertLessEqual(credit, 2 * loss)
            if unmarked <= retained:
                self.assertLessEqual(credit, 2 * loss - m * collision)
            COUNTS["rounding_profiles"] += 1

    def test_aggregate_credit_keeps_level_charge(self):
        # Rational nonnegative weights stand in for log p; not actual Data.
        weights = [Q(1), Q(3, 2), Q(2), Q(5, 2)]
        for seed in range(100):
            credit, allowed = Q(0), Q(0)
            for j, weight in enumerate(weights):
                loss = Q((seed + 3 * j) % 17, 4)
                gain = Q((2 * seed + j) % 31 - 7, 3)
                collision = Q((seed + j) % 7, 5)
                m = (seed + j) % 5
                retained = floor(3 * loss - gain)
                unmarked = ceil(m * collision + loss - gain)
                credit += (retained - min(retained, unmarked)) * weight
                allowed += 3 * loss * weight
            level_cost = Q(seed + 1, 7)
            budget = allowed + level_cost
            self.assertLessEqual(credit + Q(2, 3) * level_cost,
                                 Q(2, 3) * budget)
            self.assertLessEqual(credit, Q(2, 3) * budget)
            COUNTS["aggregate_profiles"] += 1

    def test_collision_nonneg_is_essential(self):
        loss, gain, collision, m = Q(1), Q(0), Q(-10), 1
        retained = floor(3 * loss - gain)
        unmarked = ceil(m * collision + loss - gain)
        self.assertGreater(retained - min(retained, unmarked), 2 * loss)

    def test_affordable_residual_price(self):
        # These are scalar exact-arithmetic models of the theorem premises.
        for L, budget, weight in product([2, 3, 64],
                [Q(1, 3), Q(1), Q(7, 3), Q(100)],
                [Q(1), Q(13, 10), Q(2)]):
            h = floor((L ** 41 - 1) * budget) + 1
            for u in range(floor(Q(2, 3) * budget / weight) + 1):
                self.assertGreater(max(h - u, 0) * weight,
                    (L ** 41 - Q(5, 3)) * budget)
                COUNTS["residual_profiles"] += 1

    def test_rescaling_without_price_is_rejected(self):
        L, budget = 2, Q(3)
        h = floor((L ** 41 - 1) * budget) + 1
        self.assertFalse(max(h - h, 0) > (L ** 41 - Q(5, 3)) * budget)
        # Charging u but omitting its 2/3 B allowance also gives a false bound.
        self.assertFalse(h - 2 > (L ** 41 - 1) * budget)

    def test_served_fixture_integer_constants(self):
        for p in (9239, 535919):
            self.assertTrue(p > 1 and all(p % d for d in range(2, isqrt(p) + 1)))
        self.assertEqual((535919 + 1) % 18480, 0)
        self.assertGreater(535919, 3)
        self.assertGreater(64 ** 41 - Q(5, 3), 0)
        # If p^u divides positive c, natural order gives the log-price input.
        for u, multiplier in product(range(5), (1, 2, 7, 9239)):
            c = 535919 ** u * multiplier
            self.assertEqual(c % (535919 ** u), 0)
            self.assertLessEqual(535919 ** u, c)

    def test_integral_row_action_preserves_all_depths(self):
        # f_1 has a nontrivial kernel; swap is an integral invertible row action.
        values = [Q(n, 2 ** k) for n in range(-3, 4) for k in range(3)]
        for q, x, y in product([Q(0), Q(1), Q(1, 2), Q(3, 4)], values, values):
            f1 = (q * (x + y), Q(0))
            fs = swap(f1)
            self.assertEqual(f1 == (0, 0), fs == (0, 0))
            self.assertEqual(integral(f1), integral(fs))
            self.assertEqual(depth(f1), depth(fs))
            for e in range(5):
                self.assertEqual(integral(smul(2 ** e, f1)),
                                 integral(smul(2 ** e, fs)))
            COUNTS["translated_vectors"] += 1

    def test_field_inverse_does_not_imply_integral_action(self):
        # diag(2,1/2) is invertible over Q; it does not preserve Z_(2)^2.
        x = (Q(0), Q(1))
        ax = (2 * x[0], x[1] / 2)
        self.assertTrue(integral(x))
        self.assertFalse(integral(ax))
        self.assertEqual((ax[0] / 2, 2 * ax[1]), x)

    def test_common_source_filtration_does_not_remove_translate_price(self):
        # One source direction and the swap translate give independent rows.
        # The two maps have identical source kernel and denominator preimage.
        for h in range(1, 6):
            y1, y2 = (Q(1, 2 ** h), Q(0)), (Q(0), Q(1, 2 ** h))
            self.assertEqual(depth(y1), depth(y2))
            self.assertEqual(depth(y1), h)
            determinant = (2 ** h) * (2 ** h)
            self.assertEqual(vp(determinant), 2 * h)
            self.assertGreater(vp(determinant), h)
            self.assertTrue(integral(smul(2 ** h, y1)))
            self.assertTrue(integral(smul(2 ** h, y2)))

    def test_joint_sum_kernel_is_not_product_of_kernels(self):
        # F(x1,x2) = f(x1)+f(x2), f(x)=x/4. The actual joint kernel cancels.
        self.assertEqual(Q(1, 4) + Q(-1, 4), 0)
        self.assertNotEqual(Q(1, 4), 0)
        # K = 4 Z_(2): Ksum + ker F maps to integral rows, including n=0.
        self.assertTrue(integral(()))
        for a, b, z in product(range(-4, 5), repeat=3):
            x1, x2 = Q(4 * a + z), Q(4 * b - z)
            fx = (x1 + x2) / 4
            self.assertTrue(integral((fx,)))
            COUNTS["joint_source_tuples"] += 1


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ResearchControls)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({"finite_model_controls": COUNTS,
                      "actual_Data_instances": 0,
                      "lean_proofs_checked": 0,
                      "proof_acceptance": False}, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)

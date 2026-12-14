"""Exact finite controls for RoughMoebius and SignedLocalFilter, without proof admission."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
import unittest


class RoughMoebiusControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Nat.divisors 0 is empty. Recover mu by Dirichlet inversion, independently
        # of the prime-factor formula used on the right of each comparison.
        limit = 512
        cls.divisors = [[] for _ in range(limit + 1)]
        for d in range(1, limit + 1):
            for n in range(d, limit + 1, d):
                cls.divisors[n].append(d)
        cls.mu = [0, 1]
        for n in range(2, limit + 1):
            cls.mu.append(-sum(cls.mu[d] for d in cls.divisors[n] if d != n))
        primes = [p for p in range(2, limit + 1)
                  if all(p % d for d in range(2, isqrt(p) + 1))]
        cls.factors = [{p for p in primes if n % p == 0} for n in range(limit + 1)]
        cls.primes = set(primes)

    def convolution(self, n, permitted):
        return sum(self.mu[n // d] for d in self.divisors[n] if self.factors[d] <= permitted)

    def check_mask(self, permitted):
        for n, factors in enumerate(self.factors):
            squarefree = n != 0 and all(n % (p * p) for p in factors)
            expected = (-1) ** len(factors) if squarefree and factors.isdisjoint(permitted) else 0
            self.assertEqual(self.convolution(n, permitted), expected, (n, permitted))

    def test_cutoff_divisor_identity(self):
        for cutoff in (*range(14), 31, 127, 512):
            self.check_mask({p for p in self.primes if p <= cutoff})

    def test_noncontiguous_prime_masks(self):
        for size in range(5):
            for subset in combinations((2, 3, 5, 7), size):
                self.check_mask(set(subset))

    def test_zero_unit_boundary_and_prime_powers(self):
        for n, expected in ((0, 0), (1, 1), (2, 0), (3, 0), (5, -1), (35, 1),
                            (4, 0), (27, 0), (125, 0), (72, 0), (512, 0)):
            self.assertEqual(self.convolution(n, {2, 3}), expected)
        # Omitting the smooth divisor 4 breaks cancellation at n = 4.
        self.assertEqual(self.mu[4] + self.mu[2], -1)
        self.assertEqual(self.mu[4] + self.mu[2] + self.mu[1], 0)


def moments(nodes, weights):
    pairs = tuple(zip(nodes, weights, strict=True))
    return (sum(weights), sum(w * z for z, w in pairs),
            sum(w * z ** 2 for z, w in pairs), sum(map(abs, weights)))


class SignedLocalFilterControls(unittest.TestCase):
    def test_shifted_chebyshev_on_interval(self):
        for k in range(129):
            z = Fraction(k, 128)
            self.assertLessEqual(abs(8 * z ** 2 - 8 * z + 1), 1)
        for z in (Fraction(-1, 128), Fraction(129, 128)):
            self.assertGreater(abs(8 * z ** 2 - 8 * z + 1), 1)

    def test_three_moment_bound(self):
        self.assertEqual(moments((), ()), (0, 0, 0, 0))
        nodes = (0, Fraction(1, 5), Fraction(1, 2), Fraction(1, 2), 1)
        for weights in product((Fraction(-3, 2), 0, Fraction(2, 3)), repeat=len(nodes)):
            m0, m1, m2, variation = moments(nodes, weights)
            self.assertLessEqual(abs(8 * m2 - 8 * m1 + m0), variation)

    def test_second_moment_cost(self):
        for a, b, c in combinations((Fraction(k, 8) for k in range(9)), 3):
            weights = (c - b, a - c, b - a)
            m0, m1, m2, variation = moments((a, b, c), weights)
            self.assertEqual((m0, m1), (0, 0))
            self.assertLessEqual(8 * abs(m2), variation)

    def test_sharp_three_nodes(self):
        for scale in (1, -1, Fraction(3, 7)):
            weights = (2 * scale, -4 * scale, 2 * scale)
            self.assertEqual(moments((0, Fraction(1, 2), 1), weights),
                             (0, 0, scale, 8 * abs(scale)))

    def test_both_cancellations_are_needed(self):
        for weights, expected in (((1, -1), (0, Fraction(-1, 2))), ((-2, 1), (-1, 0))):
            m0, m1, m2, variation = moments((Fraction(1, 2), 1), weights)
            self.assertEqual((m0, m1), expected)
            self.assertGreater(8 * abs(m2), variation)


if __name__ == "__main__":
    unittest.main()

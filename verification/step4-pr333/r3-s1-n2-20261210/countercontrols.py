#!/usr/bin/env python3
"""Exact finite controls for four invalid quantifier/normalization inferences.

These are abstract continuous fields, not actual primeError counterexamples.
The handback gives the all-horizon proofs; finite checks do not prove limits.
unittest checks remain active under Python -O. No third-party dependency.
"""

from fractions import Fraction
from math import isqrt
import unittest


def harmonic(n):
    return sum((Fraction(1, j) for j in range(1, n + 1)), Fraction())


def primitive_clipped_ramp_square(x, threshold):
    """Integral of min(1,max(0,t-threshold))**2 from threshold to x."""
    z = Fraction(x) - threshold
    if z <= 0:
        return Fraction()
    if z < 1:
        return z**3 / 3
    return z - Fraction(2, 3)


def delayed_complete_window_energy(label, y):
    """Exact integral on [Y,Y**(3/2)], for integer-square Y.

    R_j(x)=min(1,max(0,x-(j+2)**3)) is continuous and nonnegative.
    For each fixed label, E_j(Y)=Y**(3/2)-Y once Y >= (j+2)**3+1.
    """
    r = isqrt(y)
    if r * r != y or y < 1:
        raise ValueError("Y must be a positive integer square")
    upper = y * r
    threshold = (label + 2)**3
    return (primitive_clipped_ramp_square(upper, threshold)
            - primitive_clipped_ramp_square(y, threshold))


class QuantifierControls(unittest.TestCase):
    def test_moving_cutoff_fraction_does_not_select_fixed_label(self):
        # kappa=1, fixed A_j=1, Y_n=(n+2)^2. Every label j>=n passes,
        # while each fixed label eventually fails. With cutoff 2^(n^2),
        # bad harmonic mass <= H_(n-1) <= n, and total mass >= n^2/2.
        # Thus a vanishing moving-cutoff fraction is compatible with no Good.
        for n in (2, 4, 8, 16, 32, 64):
            y = (n + 2)**2
            for j in range(n, n + 8):
                self.assertEqual(delayed_complete_window_energy(j, y), 0)
            bad_mass = sum((Fraction(1, j) for j in range(1, n)
                            if delayed_complete_window_energy(j, y) > y), Fraction())
            self.assertLessEqual(bad_mass, harmonic(n - 1))
            self.assertLessEqual(bad_mass / Fraction(n * n, 2), Fraction(2, n))
        # Each fixed j defeats every chosen fixed positive coefficient C
        # after a genuine complete window has entered its constant tail.
        for j in (1, 3, 10):
            for amplitude in (1, 2, 10, 100):
                threshold = (j + 2)**3
                root = max(threshold + 1, amplitude + 2)
                y = root * root
                self.assertEqual(delayed_complete_window_energy(j, y), y * (root - 1))
                self.assertGreater(delayed_complete_window_energy(j, y), amplitude * y)

    def test_moving_amplitude_does_not_give_good(self):
        # Continuous R=1: E(Y)=Y^(3/2)-Y. At kappa=1 a moving A(Y)=sqrt(Y)
        # always pays, but E(Y)/Y=sqrt(Y)-1 is unbounded.
        for root in (2, 4, 8, 16, 128):
            y = root * root
            energy = y * (root - 1)
            self.assertLessEqual(energy, root * y)
            self.assertEqual(Fraction(energy, y), root - 1)
        for fixed_amplitude in (1, 10, 1000):
            root = fixed_amplitude + 2
            y = root * root
            self.assertGreater(y * (root - 1), fixed_amplitude * y)

    def test_merely_cofinal_sets_need_not_intersect(self):
        for lower_bound in range(1, 100):
            even = 2 * lower_bound
            odd = 2 * lower_bound + 1
            self.assertGreaterEqual(even, lower_bound)
            self.assertGreaterEqual(odd, lower_bound)
            self.assertNotEqual(even % 2, odd % 2)
        self.assertTrue(set(range(2, 200, 2)).isdisjoint(range(3, 200, 2)))

    def test_normalized_decay_does_not_bound_absolute_mass(self):
        # A separate exact scalar control: bad n, total n^2, ratio 1/n.
        for n in (2, 10, 100, 10000):
            self.assertEqual(Fraction(n, n * n), Fraction(1, n))
        for proposed_bound in (1, 10, 10000):
            n = proposed_bound + 1
            self.assertGreater(n, proposed_bound)
            self.assertLess(Fraction(1, n), Fraction(1, proposed_bound))

    def test_recurrent_deficit_allows_divergent_bad_mass(self):
        # Static continuous fields R_j=0 for even j, R_j=1 for odd j.
        # The even harmonic mass is H_floor(X/2)/2, unbounded; odd bad
        # mass also diverges. New recurrent-deficit premise can therefore
        # hold while the old uniform absolute bad-mass premise fails.
        for x in (4, 8, 32, 128):
            good = sum((Fraction(1, j) for j in range(2, x + 1, 2)), Fraction())
            bad = sum((Fraction(1, j) for j in range(1, x + 1, 2)), Fraction())
            self.assertEqual(good, harmonic(x // 2) / 2)
            self.assertEqual(harmonic(x) - bad, good)
            self.assertGreaterEqual(bad, good)
        for k in range(1, 10):
            # Dyadic blocks give H_(2^k) >= 1 + k/2, without floating point.
            self.assertGreaterEqual(harmonic(2**k), 1 + Fraction(k, 2))


if __name__ == "__main__":
    unittest.main(verbosity=2)

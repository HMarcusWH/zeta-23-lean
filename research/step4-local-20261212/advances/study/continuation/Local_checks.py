"""Small exact regression checks for the formulas of Local.md. No third-party dependencies."""

from fractions import Fraction
from itertools import permutations, product, combinations_with_replacement
from math import factorial, prod
from collections import Counter


def flag_constants():
    for q in (2, 13**2, 13**4):
        for k in range(1, 8):
            total = Fraction(0)
            for perm in permutations(range(k)):
                remaining = set(range(k))
                determinant = 1
                sign = 1
                while remaining:
                    a = remaining.pop()
                    b, length = perm[a], 1
                    while b != a:
                        remaining.remove(b)
                        length += 1
                        b = perm[b]
                    determinant *= q**length - 1
                    sign *= (-1) ** (length - 1)
                total += Fraction(sign, determinant)
            assert total == Fraction(factorial(k), prod(q**j - 1 for j in range(1, k + 1)))


def weight_identities():
    # Keep weights in units of 1/(2*q*P**ell).
    for R, P in product((2, 4, 6, 8), (13, 17**3)):
        ell, q = R // 2, P**R
        k, r = 5, 2
        for i, sign in product(range(R), (-1, 1)):
            def A(m, b):
                return sign * ((b == r) - (b == r - 1)) * P**m

            def B(s, d, b):
                return A(d + (s - d - i) % R, b)

            for s, d, b, t in product(range(R), range(ell + 1), range(k), range(k)):
                j = (s - d - i) % R
                omega = A(j, b) - A(j, t) if j else A(R, b)
                error = P**d * omega - (B(s, d + 1, b) - B(s, d, t))
                assert error == (0 if j else A(d, t))
                assert abs(error) <= q
            for b, s in product(range(k), range(R)):
                deep = (b >= r) == (s % 2 == 0)
                offset = (s - i - ell) % R
                root = (0 if b not in (r - 1, r) else
                        P**(offset or R) if deep else -P**offset)
                assert (-1)**s * B(s, ell + deep, b) == sign * root * P**ell

        nu = [[(b + 3) ** 2 * (s + 1) - 13 * s * s for b in range(k)] for s in range(R)]
        image = [[(-1)**s * (P * nu[(s + 1) % R][b] - nu[s][b])
                  for b in range(k)] for s in range(R)]
        for i, b in product(range(R), range(k - 1)):
            lhs = 0
            for s in range(R):
                x, y = image[s][b:b+2][::(-1)**s]
                lhs += (y - x) * P**((s - i) % R) + (q - 1) * y * (s == i)
            rhs = (q - 1) * (image[i][b + 1 - i % 2] - nu[i][b] + nu[i][b + 1])
            assert lhs == rhs


def homogeneous_action(A, degree):
    k = len(A)
    out = {}
    for inputs in combinations_with_replacement(range(k), degree):
        col = Counter()
        for outputs in product(range(k), repeat=degree):
            col[tuple(sorted(outputs))] += prod(A[a][b] for a, b in zip(outputs, inputs))
        for outputs, coeff in col.items():
            out[outputs, inputs] = coeff
    return out


def exact_transpose():
    # d >= p tests nonunit multinomials in the valuation ring.
    for A, d, p, f in (([[2, -1], [1, 3]], 14, 13, 2),
                       ([[1, 2, 0], [1, 0, -1], [-3, 5, 2]], 6, 5, 2)):
        def diagonal(indices):
            b = Fraction(p**(len(A)*f) * prod(factorial(j) for j in Counter(indices).values()),
                         factorial(d))
            assert b.denominator % p
            return b
        C, T = homogeneous_action(A, d), homogeneous_action(list(zip(*A)), d)
        for (u, v), value in C.items():
            assert diagonal(u) * value == diagonal(v) * T[v, u]


def restricted_mean():
    # k=3 and d=2. Block groups of sizes 2 and 1, x=(-1,0,1).
    # B={-2} selects the column (0,0). Its orbit span is Sym^2 of the first block.
    # Work with the rational trace after removing the common factor p^(9*f).
    entries = list(product(range(3), repeat=2))
    basis = [(0, 0), (0, 1), (1, 1)]

    def trace(a, b):
        # Trace on the basis e00, e01+e10, e11.
        count = 0
        for t in basis:
            for inp in set(permutations(t)):
                if sorted(zip(inp, t)) == sorted((a, b)):
                    count += 1
        return Fraction(count, 1 + (a != b))

    L = [[2, 1, 0], [1, 1, 0], [0, 0, -1]]
    inv = [[1, -1, 0], [-1, 2, 0], [0, 0, -1]]

    def conj(entry, new_entry):
        i, j = entry
        b, c = new_entry
        return L[i][b] * inv[c][j]

    for a, b in combinations_with_replacement(entries, 2):
        value = trace(a, b)
        assert value == sum(conj(a, u)*conj(b, v)*trace(u, v)
                            for u, v in product(entries, repeat=2))
        if a[0] + b[0] != a[1] + b[1]:
            assert value == 0
        if a[0] + b[0] == 0:
            assert value == int(a[1] + b[1] == 0)


if __name__ == "__main__":
    flag_constants()
    weight_identities()
    exact_transpose()
    restricted_mean()
    print("Local exact checks passed for flag constants, cyclic weights, transpose and restricted mean.")

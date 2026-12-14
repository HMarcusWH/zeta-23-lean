"""Finite algebra tests for Attachment.md. No imports from the Lean tree."""
from itertools import product, combinations


def valuation(p, n):
    if n == 0:
        return float("inf")
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def determinant_lengths(p, rows, precision):
    """Sum of truncated Smith valuations for an integral matrix of column rank 2."""
    small = min(valuation(p, i) for row in rows for i in row)
    both = min(valuation(p, a*d - b*c)
               for (a, b), (c, d) in combinations(rows, 2))
    assert both < float("inf")
    return min(small, precision) + min(both-small, precision)


def coupled_checks():
    count = 0
    for p in (2, 3):
        for a, b, t in product(range(4), range(4), range(3)):
            matrix = [(p**a, t * p**a), (0, p**b)]
            for extra in ([(1, 0)], [(p, 1)], [(1, p), (p, -1)],
                          [(p**2, p), (0, p**2)], [(0, 0)]):
                previous = 0
                for m in range(1, 4):
                    modulus = p**m
                    good = [z for z in product(range(modulus), repeat=2)
                            if all((x*z[0]+y*z[1]) % modulus == 0 for x, y in matrix)]
                    image = {tuple((x*u+y*v) % modulus for x, y in extra)
                             for u, v in good}
                    difference = (determinant_lengths(p, matrix, m)
                                  - determinant_lengths(p, matrix + extra, m))
                    assert len(image) == p**difference and difference >= previous
                    previous = difference
                    count += 1
    return count


def scalar_checks():
    count = 0
    for p in (2, 3, 5):
        for m in (1, 2):
            q = p**m
            for u, rho in product(range(1, q+1), repeat=2):
                if u % p == 0 or rho % p == 0 or u == 1:
                    continue
                # For the infinite cyclic group, b(n) in the basis u-1 of D.
                beta = [(u**n - 1) // (u-1) % q for n in range(9)]
                for coefficient in range(q):
                    equivariant = (u-rho)*coefficient % q == 0
                    c = [(coefficient*a) % q for a in beta]
                    cocycle = all((c[g+h] - c[g] - rho**g*c[h]) % q == 0
                                  for g, h in product(range(5), repeat=2))
                    assert equivariant == cocycle
                    count += 1
                for relation in (0, 1, p, p**2):
                    image = {relation*f % q for f in range(q) if (u-rho)*f % q == 0}
                    h = min(m, valuation(p, u-rho))
                    h2 = min(h, valuation(p, relation))
                    assert len(image) == p**(h-h2)
    return count


def cyclotomic_checks():
    count = 0
    for p, m in product((3, 5, 7, 11, 13, 17, 19, 23), range(1, 7)):
        q = p**m
        # Work one extra digit before dividing by p.
        u = pow(1+p, 1-p, p*q)
        b = (u-1)//p
        assert valuation(p, u-1) == 1 and valuation(p, b) == 0
        assert (u-1)*p**(m-1) % q == 0
        assert b*p**(m-1) % q != 0
        count += 1
    return count


if __name__ == "__main__":
    print("Scalar parameters with cocycle tests", scalar_checks())
    print("Coupled matrix and precision tests", coupled_checks())
    print("Cyclotomic valuations and precision tests", cyclotomic_checks())

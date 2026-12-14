"""Exact finite controls for Transfer.md, sections 2–4."""
from collections import Counter
from itertools import product
from math import comb, inf, prod
from fractions import Fraction


counts = Counter()


def check(label, claim):
    if not claim:
        raise ArithmeticError(label)
    counts[label] += 1


def valuation(x, p):
    if not x:
        return inf
    u = 0
    while x % p == 0:
        u += 1
        x //= p
    return u


def smith(A, p):
    """Two valuations via minors. Includes singular pivots."""
    u = min(valuation(x, p) for x in A)
    if u == inf:
        return inf, inf
    a, b, c, d = A
    return u, valuation(a*d-b*c, p) - u


def multiply(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def bad(s, t):
    return sum(u > t for u in s)


def smith_checks():
    matrices = list(product((0, 1, 2), repeat=4))
    for p in (2, 3):
        data = {A: smith(A, p) for A in matrices}
        for A, B in product(matrices, repeat=2):
            s = smith(multiply(A, B), p)
            for i in range(3):
                check("integral right factor", bad(data[A], i) <= bad(s, i))
                for j in range(3):
                    check("product", bad(s, i+j) <= bad(data[A], i) + bad(data[B], j))


def clipped_checks():
    # Test the lattice by enumerating p^-s YL intersected with L modulo p^j.
    # Work in the input modulo p^(s+j). No assumption about full rank.
    p = 2
    for A in product((0, 1, 2), repeat=4):
        a, b, c, d = A
        valuations = smith(A, p)
        for s in range(3):
            for j in (1, 2):
                m = p**(s+j)
                image = set()
                for x, y in product(range(m), repeat=2):
                    u, v = (a*x + b*y) % m, (c*x + d*y) % m
                    if u % (p**s) == v % (p**s) == 0:
                        image.add((u // p**s, v // p**s))
                bill = sum(min(j, max(0, z-s)) for z in valuations)
                check("lattice size", len(image)*p**bill == p**(2*j))
                check("tail bill", bill <= j*bad(valuations, s))


def monomial_checks():
    for k in range(2, 7):
        for a in range(k, 16):
            total = comb(a+k-1, k-1)
            freq = [comb(a-i+k-2, k-2) for i in range(a+1)]
            for h in range(a+1):
                ratio = Fraction(sum(freq[h:]), total)
                check("monomial product", ratio == prod(1-Fraction(h, a+i) for i in range(1, k)))
                check("rational exponent", Fraction((k-1)*h, a+k-1) >= Fraction(k*h, 4*a))
            # Three independent tops, weighted by exact monomial counts.
            for b in range(1, a+1):
                threshold = (3*b)//2
                paid = sum(max(0, i+j+l-threshold)*freq[i]*freq[j]*freq[l]
                           for i, j, l in product(range(a+1), repeat=3))
                bound = 3*a*3*sum(freq[b//2+1:])*total**2
                check("last-axis bill", 0 < paid <= bound)


if __name__ == "__main__":
    smith_checks()
    clipped_checks()
    monomial_checks()
    for name in sorted(counts):
        print(name, counts[name])
    print("PASS", sum(counts.values()), "exact finite controls")
    print("Synthetic matrices and monomial counts only. No global arithmetic is tested.")

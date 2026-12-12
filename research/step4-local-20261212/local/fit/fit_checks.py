"""Finite controls for OnePrime and Ribet. No test establishes the arithmetic hypotheses."""
from fractions import Fraction
from itertools import product
from math import log
from random import Random

def test_periods():
    count = 0
    for m in range(2, 26, 2):
        for k in range(2, 48, 2):
            for D in (1, 3, 10, 31):
                for q in range(0, D):
                    r = k + m - 1
                    t = 5 * r
                    assert sum(4 * j + 2 for j in range(m)) == 2 * m**2
                    assert 7 * (m // 2) + m + (m // 2) == 5 * m
                    B0, X, J, phi = 97, 13, 184, 67
                    U = J - 2 * phi
                    H = m * k * U
                    B = m * k * B0
                    V, beta, delta = -114, 39, 82
                    # Build each cost from its primitive ingredients.
                    lines_arch = 2 * (k // 2) * (B0 - J + B0 + B0)
                    lines_local = 2 * (k // 2) * (B0 + 2 * phi + 2 * X)
                    hecke = lines_arch + lines_local + 2 * (5 * m) * X
                    table = 2 * D * r * B0 + D * r * B0
                    row = V + q * beta + 2 * delta + q * (2 * m**2) * (2 * t * X)
                    volume = D * m**2 * (2 * t * X)
                    combined = 2 * row + volume + 2 * m * (table + D * hecke)
                    rhs = V + 2 * delta + q * (beta + 4 * m**2 * t * X)
                    lhs = D * (H - (4 + Fraction(3 * r, k)) * B - m * (2*k + 10*m + m*t) * X)
                    assert 2 * (rhs - lhs) == combined
                    count += 1
    return count

def test_extremal_prime():
    random = Random(134)
    primes = [2,3,5,7,11,13,17,19]
    count = 0
    for _ in range(3500):
        degree = random.randrange(1,7)
        valuations = {p: [random.randrange(-7,9) for _ in range(degree)] for p in primes}
        norm = {p: sum(v) for p,v in valuations.items()}
        charges = {p: random.randrange(0,15)/3 for p in primes}
        costs = {p: charges[p]*log(p) for p in primes}
        discrepancies = {p: -norm[p]*log(p)/degree - costs[p] for p in primes}
        support = [p for p in primes if norm[p]<0]
        if support:
            p = max(support, key=discrepancies.get)
            if -min(valuations[p])*log(p)>costs[p]+1e-12:
                continue
        assert max(discrepancies.values()) <= 1e-12
        arch_mean = sum(norm[p]*log(p) for p in primes) / degree
        assert arch_mean + sum(costs[p] for p in support) >= -1e-10
        count += 1
    return count

def subgroups(p,n):
    # In (Z/p^n)^2, choose the horizontal intersection, vertical projection
    # and horizontal coefficient of a lift of its generator.
    m=p**n
    for u,v in product(range(n+1), repeat=2):
        for w in range(p**u):
            if w * p**(n-v) % p**u:
                continue
            yield frozenset(((p**u*i + w*j) % m, p**v*j)
                            for i in range(p**(n-u)) for j in range(p**(n-v)))

def test_tate():
    count = strict = 0
    for p,n in [(2,4),(3,3),(5,2)]:
        m = p**n
        groups=list(subgroups(p,n))
        assert len(set(groups))==len(groups)
        def image(A,x):
            return frozenset(((x*r)%m,(x*s)%m) for r,s in A)
        for B in groups:
            if any(y for x,y in B):
                continue
            for vlam in range(n):
                lam = p**vlam
                for c in range(vlam,n+1):
                    C = p**c
                    for S in groups:
                        # Image after multiplying the quotient by C/lam.
                        qS = image(S,C//lam)
                        q = len(qS) // len(qS & B)
                        assert len(qS) == q * len(qS & B)
                        for Z in groups:
                            if Z <= S and len(image(Z & B,lam))==1:
                                size=len(image(Z,C))
                                assert size <= q
                                strict += size<q
                                count += 1
    return count,strict

def test_parity():
    count=0
    for p,n in [(2,5),(3,3),(5,2)]:
        mod = p**n
        for a in range(n):
            lam = p**a
            for c in range(2*a + (2 if p==2 else 0),n+1):
                C = p**c
                for b in range(n+1):
                    # A cyclic model of the quotient by coboundaries.
                    for z in range(mod):
                        if (4 * lam * z) % (p**b)==0:
                            assert ((C//lam)*z) % (p**b)==0
                            count += 1
    return count

if __name__ == "__main__":
    print("Combined cost identities", test_periods())
    print("Successful single-place controls", test_extremal_prime())
    print("Tate quotient comparisons and strict cases", test_tate())
    print("Even-class controls including p=2", test_parity())

#!/usr/bin/env python3
"""Finite exact arithmetic audits for the R3-06 higher-prime-power reduction.

This program checks bounded source algebra.  It does not certify TwistsAvoid,
Good, a cofinal horizon, an infinite tail estimate, or a selected-prime supplier.
It uses integer arithmetic and rational coefficient vectors in the formal basis
{log(p)}.  No numerical logarithm, floating-point comparison, or Python assert is
used.  The largest sieve has 64,680 bytes; large prime-power boundaries are
handled by their prime bases rather than by arrays indexed by the boundary.

Actual source interface, base 9f62bf89b4e86adcdfea155c2322859bed000bdd:
  Zeta23Arithmetic/New/Endgame/PrimeError.lean: lambdaClass, primeError
  Zeta23Arithmetic/Lib/General/NumberTheory/QuadField.lean: chiK
  Zeta23Arithmetic/Research/Step4Compression/Continuation/
    BoundaryPrimePopulation.lean: primeError_centered_kernel
"""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys


MODULUS = 18480
ALLOWED_RESIDUE = 9239
ALLOWED_PRIMES = (9239, 46199, 64679)
POSITIVE_CUBE_BASE = 21121
POSITIVE_CUBE_PRIME = 9239
PRIME_TERM_EXAMPLES = ((9239, 258721), (46199, 110881), (64679, 92401))
SOURCE_COMMIT = "9f62bf89b4e86adcdfea155c2322859bed000bdd"


class AuditFailure(RuntimeError):
    pass


class Checks:
    def __init__(self) -> None:
        self.counts: Counter[str] = Counter()

    def require(self, condition: bool, group: str, detail: str) -> None:
        # An explicit branch remains active under python -O.
        self.counts[group] += 1
        if not condition:
            raise AuditFailure(f"{group}: {detail}")


CHECKS = Checks()


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % a != 0 for a in range(3, isqrt(n) + 1, 2))


def primes_up_to(limit: int) -> list[int]:
    """A deliberately small sieve; no boundary-sized prime-power allocation."""
    CHECKS.require(limit <= 64679, "resource_bound", f"sieve limit {limit}")
    flags = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        flags[0] = 0
    if limit >= 1:
        flags[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start : limit + 1 : p] = b"\x00" * ((limit - start) // p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def legendre(a: int, d: int) -> int:
    """Euler's criterion, used only after exact primality checks on d."""
    residue = a % d
    if residue == 0:
        return 0
    value = pow(residue, (d - 1) // 2, d)
    if value == 1:
        return 1
    if value == d - 1:
        return -1
    raise AuditFailure(f"Euler residue outside {{1,-1}}: a={a}, d={d}, value={value}")


def literal_coefficient(p: int, k: int, d: int) -> int:
    """Coefficient of log(p) in actual lambdaClass(p^k), k >= 0.

    At k=0 the result is zero: p^0=1 and 1-chi_d(1)=0.  At k>0
    von Mangoldt(p^k)=log(p), giving the literal source coefficient.
    """
    return (1 - legendre(pow(p, k, d), d)) if pow(p, k, MODULUS) == 1 else 0


@dataclass(frozen=True, order=True)
class Term:
    n: int
    p: int
    k: int
    coefficient: int


def higher_naive(d: int, cutoff: int, primes: list[int]) -> list[Term]:
    """All higher prime powers, before applying the literal lambda coefficient."""
    terms: list[Term] = []
    for p in primes:
        if p * p > cutoff:
            break
        n, k = p * p, 2
        while n <= cutoff:
            coefficient = literal_coefficient(p, k, d)
            if coefficient:
                terms.append(Term(n, p, k, coefficient))
            n *= p
            k += 1
    return sorted(terms)


def higher_parity_sparse(d: int, cutoff: int, primes: list[int]) -> list[Term]:
    """Odd inert powers with exponent >=3, plus even ramified powers.

    This is the exact parity reformulation under audit.  For the large cube
    case it is used only as a finite sparse carrier, without claiming that the
    program independently enumerated all vanishing even powers up to sqrt(K).
    """
    terms: list[Term] = []
    for p in primes:
        if p**3 > cutoff:
            break
        if p == d or legendre(p, d) != -1:
            continue
        n, k = p**3, 3
        while n <= cutoff:
            if n % MODULUS == 1:
                terms.append(Term(n, p, k, 2))
            n *= p * p
            k += 2
    n, k = d * d, 2
    while n <= cutoff:
        terms.append(Term(n, d, k, 1))
        n *= d * d
        k += 2
    return sorted(terms)


def cubic_certificates(d: int, cutoff: int, terms: list[Term], label: str) -> dict:
    """Log-free finite certificates for the H_d counting argument."""
    multiplicities: dict[int, int] = defaultdict(int)
    ramified_count = 0
    for term in terms:
        CHECKS.require(term.n == term.p**term.k, "term_identity", label)
        CHECKS.require(term.n <= cutoff, "term_identity", label)
        CHECKS.require(term.k >= 2, "term_identity", label)
        CHECKS.require(term.coefficient == literal_coefficient(term.p, term.k, d),
                       "term_identity", label)
        if term.p == d:
            CHECKS.require(term.coefficient == 1 and term.k % 2 == 0,
                           "ramified_certificate", label)
            ramified_count += 1
        else:
            CHECKS.require(term.coefficient == 2 and term.k >= 3 and term.k % 2 == 1,
                           "cubic_certificate", label)
            CHECKS.require(term.p**3 <= cutoff, "cubic_certificate", label)
            multiplicities[term.p] += term.coefficient
    for p, weighted_multiplicity in multiplicities.items():
        CHECKS.require(p**weighted_multiplicity <= cutoff,
                       "cubic_certificate", f"{label}: {p}^{weighted_multiplicity} <= {cutoff}")
    CHECKS.require(d ** (2 * ramified_count) <= cutoff,
                   "ramified_certificate", f"{label}: ramified count {ramified_count}")
    return {
        "unramified_support": sorted(multiplicities),
        "weighted_multiplicities": dict(sorted(multiplicities.items())),
        "ramified_count": ramified_count,
    }


Vector = dict[int, Fraction]


def clean(vector: dict[int, Fraction]) -> Vector:
    return {p: value for p, value in sorted(vector.items()) if value}


def add(a: Vector, b: Vector, sign: int = 1) -> Vector:
    result: dict[int, Fraction] = defaultdict(Fraction)
    for p, coefficient in a.items():
        result[p] += coefficient
    for p, coefficient in b.items():
        result[p] += sign * coefficient
    return clean(result)


def centered_tail_audit(terms: list[Term], cutoff: int, x: Fraction, label: str) -> None:
    """Exact formal-log identity for the displayed finite carrier.

    L_K - sum_{n<=x} lambda(n)(1/n-1/x)
       = sum_{x<n<=K} lambda(n)/n + H(x)/x >= 0.
    Coefficientwise nonnegativity proves the sign because every p>1.
    """
    CHECKS.require(Fraction(1) <= x <= cutoff, "tail_domain", label)
    total: dict[int, Fraction] = defaultdict(Fraction)
    kernel: dict[int, Fraction] = defaultdict(Fraction)
    late: dict[int, Fraction] = defaultdict(Fraction)
    count_over_x: dict[int, Fraction] = defaultdict(Fraction)
    for term in terms:
        CHECKS.require(term.n <= cutoff, "tail_domain", label)
        coefficient = Fraction(term.coefficient)
        total[term.p] += coefficient / term.n
        if term.n <= x:
            kernel[term.p] += coefficient * (Fraction(1, term.n) - Fraction(1) / x)
            count_over_x[term.p] += coefficient / x
        else:
            late[term.p] += coefficient / term.n
    total_v, kernel_v = clean(total), clean(kernel)
    late_v, count_v = clean(late), clean(count_over_x)
    left = add(total_v, kernel_v, -1)
    right = add(late_v, count_v)
    CHECKS.require(left == right, "centered_tail_identity", label)
    CHECKS.require(all(value >= 0 for value in right.values()), "centered_tail_sign", label)
    if count_v:
        CHECKS.require(left != late_v, "negative_control_omitted_H_over_x", label)
    if kernel_v:
        CHECKS.require(add(total_v, kernel_v) != right,
                       "negative_control_wrong_kernel_sign", label)
        wrong_center_difference = add({p: -v for p, v in total_v.items()}, kernel_v, -1)
        CHECKS.require(any(value < 0 for value in wrong_center_difference.values()),
                       "negative_control_wrong_center_shift", label)


def main() -> None:
    print("R3-06 finite exact source-algebra audits")
    print(f"source_commit={SOURCE_COMMIT}")
    print(f"script_sha256={sha256(Path(__file__).read_bytes()).hexdigest()}")
    print(f"python={sys.version.split()[0]} optimize={sys.flags.optimize}")
    print("scope=finite controls only; no TwistsAvoid/Good/cofinality/supplier/Lean certificate")

    for d in ALLOWED_PRIMES:
        CHECKS.require(is_prime(d), "allowed_prime", f"d={d} is prime")
        CHECKS.require(d % MODULUS == ALLOWED_RESIDUE, "allowed_prime", f"d={d} residue")
        CHECKS.require(d % MODULUS != 1 and pow(d, 2, MODULUS) == 1,
                       "allowed_prime", f"d={d} exact residue order two")
    primes = primes_up_to(max(ALLOWED_PRIMES))
    CHECKS.require(primes[-1] == max(ALLOWED_PRIMES), "prime_enumeration", "last base")
    print(f"allowed_primes={ALLOWED_PRIMES} sieve_limit={max(ALLOWED_PRIMES)} prime_bases={len(primes)}")

    # Verify both the character power rule and actual arithmetic coefficient.
    for d in ALLOWED_PRIMES:
        for p in primes:
            chi = legendre(p, d)
            for k in (0, 1, 2, 3, 4, 5, 6, 8):
                CHECKS.require(legendre(pow(p, k, d), d) == chi**k,
                               "quadratic_power_rule", f"d={d},p={p},k={k}")
                expected = 0
                if k > 0 and pow(p, k, MODULUS) == 1:
                    expected = 1 - chi**k
                CHECKS.require(literal_coefficient(p, k, d) == expected,
                               "literal_lambda_formula", f"d={d},p={p},k={k}")
                if p != d and k > 0 and k % 2 == 0:
                    CHECKS.require(literal_coefficient(p, k, d) == 0,
                                   "unramified_even_vanishes", f"d={d},p={p},k={k}")
            expected_prime = 2 if p % MODULUS == 1 and chi == -1 else 0
            CHECKS.require(literal_coefficient(p, 1, d) == expected_prime,
                           "prime_term_formula", f"d={d},p={p}")
        for k in range(13):
            CHECKS.require(literal_coefficient(d, k, d) == (1 if k > 0 and k % 2 == 0 else 0),
                           "ramified_positive_even_iff", f"d={d},k={k}")
    for d, p in PRIME_TERM_EXAMPLES:
        CHECKS.require(is_prime(p), "positive_prime_term", f"p={p} prime")
        CHECKS.require(p % MODULUS == 1 and legendre(p, d) == -1,
                       "positive_prime_term", f"d={d},p={p} predicates")
        CHECKS.require(literal_coefficient(p, 1, d) == 2,
                       "positive_prime_term", f"d={d},p={p} coefficient two")
    print(f"positive_prime_terms={PRIME_TERM_EXAMPLES}")

    for d in ALLOWED_PRIMES:
        cutoffs = (1, 1000, 1_000_000, d*d - 1, d*d, d*d + 1)
        for cutoff in cutoffs:
            naive = higher_naive(d, cutoff, primes)
            sparse = higher_parity_sparse(d, cutoff, primes)
            label = f"d={d},K={cutoff}"
            CHECKS.require(naive == sparse, "naive_sparse_equal", label)
            certificate = cubic_certificates(d, cutoff, naive, label)
            CHECKS.require(any(t.p == d for t in naive) == (cutoff >= d*d),
                           "d_square_boundary", label)
            x_values = {Fraction(1), Fraction(cutoff), max(Fraction(1), Fraction(cutoff, 2))}
            for boundary in (d*d - 1, d*d, d*d + 1):
                if 1 <= boundary <= cutoff:
                    x_values.add(Fraction(boundary))
            for x in sorted(x_values):
                centered_tail_audit(naive, cutoff, x, f"{label},x={x}")
            print("naive_sparse_case=" + json.dumps({
                "d": d, "K": cutoff, "nonzero_terms": len(naive),
                "tail_points": len(x_values), **certificate,
            }, sort_keys=True))

    p, d = POSITIVE_CUBE_BASE, POSITIVE_CUBE_PRIME
    cube = p**3
    CHECKS.require(is_prime(p), "positive_cube", "cube base is prime")
    CHECKS.require(p % MODULUS != 1 and pow(p, 3, MODULUS) == 1,
                   "positive_cube", "nontrivial cube residue")
    CHECKS.require(legendre(p, d) == -1 and literal_coefficient(p, 3, d) == 2,
                   "positive_cube", "actual positive cube coefficient")
    CHECKS.require(literal_coefficient(18481, 3, d) == 0 and is_prime(18481),
                   "negative_control_split_cube", "class-one cube can have zero coefficient")
    sparse_large = higher_parity_sparse(d, cube + 1, primes)
    CHECKS.require(Term(cube, p, 3, 2) in sparse_large, "positive_cube", "cube included at boundary")
    CHECKS.require(Term(cube, p, 3, 2) not in higher_parity_sparse(d, cube - 1, primes),
                   "positive_cube", "cube excluded below boundary")
    certificates = cubic_certificates(d, cube + 1, sparse_large, "positive-cube finite carrier")
    for x in (Fraction(1), Fraction(d*d - 1), Fraction(d*d), Fraction(d*d + 1),
              Fraction(cube - 1), Fraction(cube), Fraction(cube + 1)):
        centered_tail_audit(sparse_large, cube + 1, x, f"positive-cube carrier,x={x}")
    print("positive_cube_case=" + json.dumps({
        "d": d, "p": p, "p_cubed": cube, "coefficient": 2,
        "carrier": [term.__dict__ for term in sparse_large],
        "large_case_method": "finite parity carrier; no sqrt(K)-sized literal enumeration",
        **certificates,
    }, sort_keys=True))

    # Additional exact ramified-count boundaries without a large prime sieve.
    for d in ALLOWED_PRIMES:
        for count in (1, 2, 3, 4):
            cutoff = d ** (2 * count)
            component = [Term(d**(2*r), d, 2*r, 1) for r in range(1, count + 1)]
            certificate = cubic_certificates(d, cutoff, component, "isolated ramified component")
            CHECKS.require(certificate["ramified_count"] == count,
                           "ramified_multiple_power_boundary", f"d={d},count={count}")
            centered_tail_audit(component, cutoff, Fraction(cutoff), "isolated ramified component")
    CHECKS.require(Fraction(2, 3840**2) == Fraction(1, 7372800),
                   "interpolation_constant", "exact grid error coefficient")

    print("check_counts=" + json.dumps(dict(sorted(CHECKS.counts.items())), sort_keys=True))
    print(f"total_checks={sum(CHECKS.counts.values())}")
    print("FINITE_SOURCE_ALGEBRA_AUDIT_PASS")
    print("No infinite arithmetic bound, selected prime, TwistsAvoid, Good, cofinal horizon, or Lean compilation is claimed.")


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"FINITE_SOURCE_ALGEBRA_AUDIT_FAIL: {type(error).__name__}: {error}", file=sys.stderr)
        raise

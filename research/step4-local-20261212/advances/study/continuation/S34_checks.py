"""Independent arithmetic and finite matrix checks for S34.md.

Run with Python 3. No files are read or written. No theorem authority attaches
to the checks. Arithmetic uses exact fractions. The universally quantified
geometric and arithmetic inputs are outside this script.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import floor, ceil


def require(condition):
    if not condition:
        raise ArithmeticError("S34 check failed")


def det(A):
    n = len(A)
    if n == 0:
        return 1
    return sum((-1) ** j * A[0][j]
               * det([row[:j] + row[j + 1:] for row in A[1:]])
               for j in range(n))


def validate_minors():
    trials = 0
    for n in range(1, 7):
        for r in range(n + 1):
            A = [[(i + 2) ** j for j in range(n)] for i in range(n-r)]
            for J in combinations(range(n), n-r):
                H = [[row[j] for j in J] for row in A]
                for p, h in ((2, 1), (3, 0), (7, 3)):
                    M = A + [[(p ** h) * (i == j) for j in range(n)]
                             for i in range(n) if i not in J]
                    require(abs(det(M)) == abs(det(H)) * p ** (r*h))
                    trials += 1
    return trials


def validate_constants():
    # Bounds are monotone above ell=4096. Use b >= ell^3 and
    # ell^(1/6) <= ell/1024 for ell >= 4096.
    ell = 4096
    require(Q(19, 10**6) < (Q(1, 100) - Q(1001, 10**9))**2)
    require(Q(100, 99) * (Q(1000002, 10**6) + Q(1, ell)) < Q('1.02'))
    require(Q(100, 99) * (2 + Q(1, ell)) < Q('2.03'))
    require(Q(480, ell**2) + Q(136, 1024*ell) < Q('.001'))
    require(Q(2, ell**2) + Q('2.04') / ell**4 < Q('.001'))
    require(3 + 2*Q('.251')*Q('2.03') + Q('.001') < Q('4.1')*Q('.999'))
    require(3 + 2*Q('.001')*Q('2.03') + Q('.001') < Q('3.01')*Q('.999'))
    require(3 + 2*Q('.001')*Q('2.03') + Q('.001') + Q(1, 4*ell) < 4*Q('.999'))
    require(Q(4, ell) + Q(1, 4) < 1)


def validate_clearance():
    cases = 0
    for p in (2, 3, 13, 61, 535919):
        for o in (1, 3, 5, 7):
            for m in (1, 2, 64, 10**9):
                for loss in (1, 2, Q(9, 4), 103):
                    for gain in (0, Q(5, 7), 45, 10**16):
                        mc = m * Q(p ** o, p ** (2*o) - 1)
                        h = ceil(mc + loss - gain) - floor(3*loss - gain)
                        require(h <= mc + 2 - 2*loss <= Q(2*m, p**o))
                        cases += 1
    return cases


if __name__ == "__main__":
    validate_constants()
    print("S34 constants passed")
    print("Rectangular-minor completions:", validate_minors())
    print("Ceiling and floor comparisons:", validate_clearance())

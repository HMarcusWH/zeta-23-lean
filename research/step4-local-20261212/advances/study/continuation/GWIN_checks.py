"""Finite consistency checks for GWIN.md. No zeta input or asymptotic proof."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

def require(statement, reason):
    if not statement:
        raise ArithmeticError(reason)

def interval_feasible(rows, cap, target):
    lower, upper = Q(0), Q(cap)
    for slope, intercept in rows:
        if slope == 0:
            if intercept < target:
                return False
        elif slope < 0:
            lower = max(lower, Q(intercept - target, slope))
        else:
            upper = min(upper, Q(intercept - target, slope))
    return lower <= upper

def single_and_pair_tests(rows, cap, target):
    return (
        all(target <= r - cap * min(b, 0) for b, r in rows)
        and all((v - u) * target <= v * ru - u * rv
                for u, ru in rows for v, rv in rows if u < 0 < v)
    )

def main():
    require(Q(123, 2)**3 * Q(3, 320) < 14**3, "Khale strip")
    require(Q(9, 128) < Q(1, 14), "disk coverage")
    require(Q(1, 8) - Q(1, 20) == Q(3, 40), "truncation exponent")
    require(min(Q(3, 40), Q(1, 8), Q(1, 16)) > Q(1, 20), "decay margin")
    require(Q(1, 20) - Q(1, 25) == Q(1, 100), "weighted slack")
    require(2048**3 > 2 * 75**5, "tail threshold")
    cases = feasible = 0
    values = range(-2, 3)
    for size in range(5):
        for rows in combinations_with_replacement(list(product(values, repeat=2)), size):
            for cap, target in product([1, 2, 4], values):
                verdict = interval_feasible(rows, cap, target)
                require(verdict == single_and_pair_tests(rows, cap, target),
                        (rows, cap, target))
                cases += 1
                feasible += int(verdict)
    require((cases, feasible) == (356265, 141386), "case inventory")
    print(f"Six rational checks and {cases} finite systems passed, {feasible} feasible.")

if __name__ == "__main__":
    main()

"""Finite integer and rational checks for Native.md. No asymptotic inference."""
from collections import Counter
from fractions import Fraction
from math import gcd


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def mobius(limit, y):
    ptest = bytearray([1]) * (limit + 1)
    result = [1] * (limit + 1)
    result[0] = 0
    for p in range(2, limit + 1):
        if not ptest[p]:
            continue
        for n in range(p, limit + 1, p):
            ptest[n] = 0
            result[n] = -result[n] if p > y else 0
        for n in range(p * p, limit + 1, p * p):
            result[n] = 0
    return result


def rectangles(w, lo, hi):
    """Cover 0<=i,j<w, lo<=i-j<=hi by disjoint dyadic squares."""
    stack = [(0, 0, w)]
    while stack:
        i, j, b = stack.pop()
        least = i - j - b + 1
        largest = i - j + b - 1
        if largest < lo or hi < least:
            continue
        if lo <= least and largest <= hi:
            yield i, j, b
        else:
            require(b > 1)
            t = b // 2
            stack.extend((i + di, j + dj, t) for di in (0, t) for dj in (0, t))


def check_cover():
    cases = 0
    peak = 0
    for w in (1, 2, 4, 8, 16, 32):
        for lo in range(-w, w + 1):
            for hi in range(lo, w + 1):
                seen = set()
                rows, cols = Counter(), Counter()
                for i, j, b in rectangles(w, lo, hi):
                    require(2 * b - 1 <= hi - lo + 1)
                    rows[i, b] += 1
                    cols[j, b] += 1
                    for a in range(i, i + b):
                        for c in range(j, j + b):
                            require((a, c) not in seen)
                            seen.add((a, c))
                peak = max(peak, max(rows.values(), default=0), max(cols.values(), default=0))
                require(seen == {(a, c) for a in range(w) for c in range(w) if lo <= a - c <= hi})
                cases += 1
    require(peak <= 8)
    return cases, peak


def grouped(mu, rough, low, r, lo, hi):
    """Inclusion-exclusion followed by the rectangle decomposition in §5."""
    total = 0
    for q in range(1, r + 1):
        if not rough[q]:
            continue
        lower, upper = -((-lo) // q), hi // q
        if lower > upper:
            continue
        w = 1 << (r // q).bit_length()
        charges = [0]
        for i in range(w):
            value = rough[i] if low <= i * q <= r and gcd(i, q) == 1 else 0
            charges.append(charges[-1] + value)
        for i, j, b in rectangles(w, lower, upper):
            total += mu[q] * (charges[i+b] - charges[i]) * (charges[j+b] - charges[j])
    return total


def check_sums():
    count, cutoff_count, pairs, tail_count = 0, 0, 0, 0
    mu = mobius(128, 1)
    for y in (1, 2, 3, 5, 11, 25, 49):
        rough = mobius(128**2, y)
        for r in (1, 2, 7, 19, 32, 63, 101, 128):
            for low in sorted({1, r // 2 + 1, max(r - 8, 1)}):
                shifts = Counter()
                for m in range(low, r + 1):
                    for n in range(low, r + 1):
                        val = rough[m*n]
                        require(val == rough[m] * rough[n] * (gcd(m, n) == 1))
                        shifts[m-n] += val
                        pairs += 1
                sq = [sum(rough[n] for n in range(low, r+1) if n % q == 0)**2
                      for q in range(1, r + 1)]
                require(sum(shifts.values()) == sum(mu[q]*sq[q-1] for q in range(1, r+1)))
                tail_count += 1
                for lo, hi in ((-r, r), (-r+2, -1), (-3, 3), (0, 0), (1, 1),
                               (r//3, 2*r//3), (r//2, r), (-2*r, -r), (r, 2*r)):
                    if lo <= hi:
                        direct = sum(cost for h, cost in shifts.items() if lo <= h <= hi)
                        require(grouped(mu, rough, low, r, lo, hi) == direct)
                        count += 1
                # Exact integral boundary, with equality assigned to the short range.
                short = sum(cost for h, cost in shifts.items() if abs(h)**8 <= r**7)
                far = 2*sum(cost for h, cost in shifts.items() if h > 0 and h**8 > r**7)
                require(far + short == sum(shifts.values()))
                cutoff_count += 1
    return pairs, tail_count, count, cutoff_count


def check_exclusion():
    tests = 0
    for y in (1, 3, 7, 13):
        rough = mobius(256, y)
        for q in range(1, 81):
            if not rough[q]:
                continue
            for n in range(1, 257):
                smooth_sum = 0
                for e in range(1, n + 1):
                    if n % e:
                        continue
                    u = e
                    while gcd(u, q) != 1:
                        u //= gcd(u, q)
                    if u == 1:
                        smooth_sum += rough[n // e]
                require(smooth_sum == rough[n] * (gcd(n, q) == 1))
                tests += 1
    return tests


def check_exponents():
    def delta(a):
        return max(4*a/(3-2*a), (30*a-2)/13)

    tests = 0
    for i in range(61):
        a = Fraction(i, 120)
        require(4*a/3 <= delta(a) <= 2*a)
        for k in range(i+1):
            b = Fraction(k, 120)
            require(0 <= delta(a) - delta(b) <= 3*(a-b))
            for u in (Fraction(1, 8), Fraction(2, 3), Fraction(9, 10), Fraction(1)):
                exponent = 2*(a-b) + u*delta(b)
                require(exponent >= u*4*a/3)
                if u <= Fraction(2, 3):
                    require(exponent >= u*delta(a))
                tests += 1
    return tests


if __name__ == "__main__":
    print("Band covers and peak number of partners:", check_cover())
    print("Pair identities, divisor sums, clipped bands, sharp cutoffs:", check_sums())
    print("Local exclusion convolution coefficients:", check_exclusion())
    print("Rational exponent tests:", check_exponents())

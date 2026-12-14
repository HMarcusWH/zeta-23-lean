"""Exact finite checks of Events.md §2 using the pinned Encabulator ramp.

Run python -B checks.py --analysis /path/to/companions/discovery/analysis.
Outputs JSON to stdout and writes no files. Python standard library only.
"""
import argparse
from bisect import bisect_right
from hashlib import sha256
import importlib.util
import json
from math import isqrt
from pathlib import Path
import sys

UPSTREAM = "56a3a365990f26c685ac29d785cf4a8d4f3ef16a91dde770ae9a7f5330c5f33e"
G = 2 ** 136
LIMIT = 16


def check(ok, message):
    if not ok:
        raise ValueError(message)


def load(path):
    source = path / "ramp.py"
    check(sha256(source.read_bytes()).hexdigest() == UPSTREAM, "upstream source digest")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("ramp", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    check(module.GRID == G, "grid scale")
    return module


def ceil_ratio(x, y):
    return -((-x) // y)


def units(pair):
    lo, hi = (q * G for q in pair)
    check(lo.denominator == hi.denominator == 1 and lo <= hi, "interval grid")
    return int(lo), int(hi)


def render(pair, denom, places=12):
    def decimal(z):
        digits = str(z).rjust(places + 1, "0")
        return digits[:-places] + "." + digits[-places:]
    return [decimal(pair[0] * 10**places // denom),
            decimal(ceil_ratio(pair[1] * 10**places, denom))]


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)
    powers = []
    for p in range(2, limit + 1):
        if prime[p]:
            m = p
            while m <= limit:
                powers.append([m, p])
                m *= p
    return sorted(powers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--analysis", type=Path, required=True)
    source = load(parser.parse_args().analysis)
    limit = 2 * (1 << LIMIT)
    events = sieve(limit)
    check(events == source._enumerate(limit), "prime power enumeration")
    primes = [p for m, p in events if m == p]
    logs = {p: units(source._log(p)) for p in primes}
    euler = units(source._gamma())
    # Slopes sum log(base)/m, masses sum log(base), outward on grid 1/G.
    prefix = [(0, 0, 0, 0)]
    points = []
    for m, p in events:
        points.append(m)
        a, b, c, d = prefix[-1]
        l, r = logs[p]
        prefix.append((a+l//m, b+ceil_ratio(r, m), c+l, d+r))

    # J(z/R) = sum Lambda(m) [z/(Rm)-1]_+, in units 1/(G R).
    def primitive(z, R):
        a, b, c, d = prefix[bisect_right(points, z//R)]
        return z*a - R*d, z*b - R*c

    # Full ramp at z/R, including Euler's constant and all prior events.
    def ramp(z, R):
        l, r = primitive(z, R)
        a, b = units(source._log(z))
        c, d = units(source._log(R))
        return l+z*(G+euler[0]-b+c), r+z*(G+euler[1]-a+d)

    out = []
    for n in range(4, LIMIT+1):
        X, k, b = 1 << n, isqrt(n-1)+1, n.bit_length()
        R = 1 << k
        centers = [p for p in primes if X <= p <= X + X//b]
        check(centers and centers[-1]*(R+1) <= limit*R, "coverage")
        # R times the main coefficient in (6), in units 1/G.
        below, center, above = [units(source._log(R+i)) for i in (-1, 0, 1)]
        cost = tuple((R-1)*below[i] + (R+1)*above[i] - 2*R*center[1-i]
                     for i in (0, 1))
        mlo, mhi = 0, 0
        scores = []
        for p in centers:
            # Sum the local triangle directly. Each term is an integer times
            # log(base)/m with the same denominator G R before dividing by m.
            j0 = bisect_right(points, p*(R-1)//R)
            j1 = bisect_right(points, p*(R+1)//R)
            lo, hi = -p*cost[1], -p*cost[0]
            for j in range(j0, j1):
                m, base = events[j]
                a, z = logs[base]
                weight = p - R*abs(m-p)
                check(weight >= 0, "support")
                lo += weight*a//m
                hi += ceil_ratio(weight*z, m)
            # Replay the full difference with all earlier events included.
            left, mid, right = [ramp(p*(R+i), R) for i in (-1, 0, 1)]
            check(max(lo, left[0]+right[0]-2*mid[1]) <=
                  min(hi, left[1]+right[1]-2*mid[0]), "ramp identity")
            # Y_h(p)^2 in units 1/G^2.
            lower = max(0, lo, -hi)**2//p
            upper = ceil_ratio(max(abs(lo), abs(hi))**2, p)
            check(0 <= lower <= upper < (G*(8+4*k))**2, "finite bound")
            mlo += lower
            mhi += upper
            scores.append((lower, upper, p))
        scores.sort(reverse=True)
        a, z, p = scores[0]
        check(all(a > other for _, other, _ in scores[1:]), "unique maximizer")
        out.append({"n": n, "count": len(centers), "maximizer": p,
                    "maxSq": render((a, z), G**2),
                    "meanSq": render((mlo, mhi), G**2*len(centers))})
    print(json.dumps({"rampSha256": UPSTREAM, "rows": out,
                      "centers": sum(row["count"] for row in out)}, indent=2))


if __name__ == "__main__":
    main()

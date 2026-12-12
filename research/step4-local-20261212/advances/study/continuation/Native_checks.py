"""Finite checks for Native.md. Standard Python 3, no dependencies.

V and y below are small illustrative shells for label identities. They
are not asserted to arise from the asymptotic complete-shell selector.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def delta(b):
    return max(4*b/(3-2*b), (30*b-2)/13)


def graph_multiplier(n, factors, edges, y):
    """Coefficient of F times the graph multiplier by direct convolution."""
    ans = 0
    for length in range(1, len(edges)+1):
        for selected in combinations(edges, length):
            vertices = set().union(*selected)
            h = prod(vertices)
            if n % h == 0:
                q = n // h
                if vertices.isdisjoint(factors[q]) and all(p > y for p in factors[q]):
                    if len(set(factors[q])) == len(factors[q]):
                        ans += (-1)**(length+1+len(vertices)+len(factors[q]))
    return ans


def cost(positive, negative, sign, removed, expected):
    center = (expected-removed)/2
    first, second = (positive, negative) if sign > 0 else (negative, positive)
    value = 4*max(first-center, 0)*max(center-second, 0)
    disc = positive+negative+removed-expected
    assert value == max(max(sign*(positive-negative), 0)**2-disc**2, 0)
    return value


def check_graphs():
    y = 3
    v = 4096
    factors = [[] for _ in range(2*v)]
    for p in range(2, 2*v):
        if not factors[p]:
            for n in range(p, 2*v, p):
                m = n
                while m % p == 0:
                    m //= p
                    factors[n].append(p)
    raw = [(-1)**len(ff) if len(set(ff)) == len(ff) and all(p > y for p in ff)
           else 0 for ff in factors]
    edge_list = list(combinations([5, 7, 11, 13], 2))
    cache = {a: (prod(set().union(*a)), len(set().union(*a))) for size in range(1, 7)
             for a in combinations(edge_list, size)}
    graph_count = cost_count = mixed_count = 0
    for size in range(len(edge_list)+1):
        for chosen in combinations(edge_list, size):
            graph_count += 1
            g = [0]*(2*v)
            for k in range(1, len(chosen)+1):
                for a in combinations(chosen, k):
                    h, l = cache[a]
                    vertices = set().union(*a)
                    for n in range(h, 2*v, h):
                        if vertices.isdisjoint(factors[n//h]):
                            g[n] += (-1)**(k+1+l)*raw[n//h]
            for n in range(v, 2*v):
                count = sum(p in factors[n] and q in factors[n] for p, q in chosen)
                mixed_count += bool(raw[n] and count > 1)
                assert g[n] == (raw[n] if count else 0)
                if n % 127 == 0:
                    assert g[n] == graph_multiplier(n, factors, chosen, y)
            for depth in range(6):
                width = v >> depth
                for start in range(v, 2*v, width):
                    survivors = [raw[n]-g[n] for n in range(start, start+width)]
                    pos, neg = survivors.count(1), survivors.count(-1)
                    removed = sum(map(abs, g[start:start+width]))
                    # Identities hold for any real density, so use an exact rational.
                    expected = F(31*width, 100)
                    for sign in (-1, 1):
                        val = cost(pos, neg, sign, removed, expected)
                        pair_count = min(pos, neg)
                        assert val == cost(pos-pair_count, neg-pair_count, sign,
                                           removed+2*pair_count, expected)
                        cost_count += 1
    assert mixed_count > 0
    print(graph_count, "graphs,", graph_count*v, "label checks,", mixed_count,
          "multi-edge rough squarefree incidences,", cost_count, "oriented cost checks")


def check_bounds():
    grid = [F(i, 100) for i in range(51)]
    for b in grid:
        assert 4*b/3 <= delta(b) <= 2*b
        for a in grid:
            if a >= b:
                assert 0 <= delta(a)-delta(b) <= 3*(a-b)
    tests = 0
    for a in grid[1:]:
        for alpha in map(F, ['1/10', '1/5', '2/5', '49/100']):
            for c in map(F, ['1/100', '1/20', '1/10', '6/25']):
                rhs = c+max(1-2*alpha-4*c/3, 0)*a
                assert (a > rhs) == (a > max(c, c/(2*alpha+4*c/3)))
                assert max(c*(1-delta(b))+(1-2*alpha)*b
                           for b in grid if b <= a) <= rhs
                for w in [F(0), c/3, c]:
                    cap = (c+w)/2+max(1-2*alpha-2*c/3, 0)*a
                    assert (cap < a) == (a > max((c+w)/2, (c+w)/(4*alpha+4*c/3)))
                tests += 1
    print(tests, "graph exponent comparisons on a rational grid")


if __name__ == "__main__":
    check_graphs()
    check_bounds()

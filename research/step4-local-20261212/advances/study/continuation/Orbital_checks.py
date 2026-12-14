"""Exact scalar bounds and small binary Fourier tests for Orbital.md.
No source datum, automorphic estimate, or Lean elaboration is certified.
"""
from fractions import Fraction as Q
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("Orbital check failed")


def scalar():
    # z=1/b. After subtracting 1 and dividing by z^6, all series
    # coefficients in the bound for a3 are nonnegative.
    z = Q(1, 1000)
    K = (1 + z**6) * (1 + z**9) * ((1 + 2*z**9)*(1 + z**6) + z**10)
    require(K <= 4)
    a3 = ((K + 12*z**15 + 9*z**30)/(1 - 2*z**9) - 1)/z**6
    require(a3 < Q(2000001, 1000000))
    require(1 + Q(3, 2)*z**5 + 6*z**7 < Q(1001, 1000))
    v = Q(2000001, 1000000) + 2*(3*z**9 + Q(1002, 1000)*z**2)
    require(v < Q(200001, 100000))
    require(10000*v < 20001)
    require(4*v < 9)
    require(Q(198, 200)/2 > Q(1, 4))
    # Tail budget at minimum rank and inductive ratios
    r = 10000
    require(8*r**3 <= 2**(r//2))
    require(12800*r**7 <= 2**r)
    require((r+1)**7 < 2*r**7)
    require((r+1)**6 < 2*r**6)
    require(Q(11,2) + Q(22,2000) < 6)
    require(v < Q(3, 2)**2)
    require((Q(1414, 1000) + Q(3, 2)*z**2)**2 < 2)
    a = Q(414, 2414)
    require(4*(a + a**3/3) > Q(69, 100))
    print("Scalar bounds verified, including both finite-system factors and the vacuum tail.")


def binary_group(dim):
    def action(cols, v):
        acc = 0
        for j, c in enumerate(cols):
            if (v >> j) & 1:
                acc ^= c
        return acc
    n = 2**dim
    for cols in product(range(1, n), repeat=dim):
        p = tuple(action(cols, i) for i in range(n))
        if len(set(p)) == n:
            yield p


def sign(v, u):
    return 1 if (v & u).bit_count() % 2 == 0 else -1


def fourier():
    # A nonnegative autocorrelation restricted to a subgroup is positive type.
    tests = minors = 0
    for dim in [2, 3]:
        n = 2**dim
        group = list(binary_group(dim))
        require(len(group) == {2:6, 3:168}[dim])
        for seed in range(5):
            f = {p: (i*i + seed*i + 3*seed) % 13 for i, p in enumerate(group)}
            E = {g: sum(f[p]*f[tuple(p[x] for x in g)] for p in group) for g in group}
            for fix in [False, True]:
                mass = {g:w for g,w in E.items() if not fix or g[1] == 1}
                total = sum(mass.values())
                primal = {v:sum(w for g,w in mass.items() if g[v] == v)
                          for v in range(1, n)}
                dual = {u:sum(w for g,w in mass.items()
                              if all(sign(g[x], u) == sign(x, u) for x in range(n)))
                        for u in range(1, n)}
                for v, u in product(range(1,n), repeat=2):
                    corr = sum(w*sign(g[v],u) for g,w in mass.items())
                    require(corr*corr <= n*primal[v]*dual[u])
                    tests += 1
                for l in range(1, dim+1):
                    end = 2**l
                    # Reverse the basis in the second frame
                    ys = [int(format(j, "0"+str(dim)+"b")[::-1],2) for j in range(end)]
                    def in_kernel(g, v):
                        return all(sign(g[v],u) == 1 for u in ys)
                    counts = {g:sum(in_kernel(g,v) for v in range(1,end)) for g in mass}
                    size = sum(w*counts[g] for g,w in mass.items())
                    transform = sum(w*sign(g[v],u) for g,w in mass.items()
                                    for v in range(1,end) for u in ys)
                    require(end*size == transform)
                    singular = sum(w for g,w in mass.items() if counts[g])
                    require(singular <= size)
                    bound = max([primal[v] for v in range(1,end)] + [dual[u] for u in ys[1:]])
                    require(max(0, singular-total)**2 <= (end-1)**2*n*bound**2)
                    minors += 1
    print(tests, "exact binary Fourier pair tests and", minors, "singular-mass tests passed.")


if __name__ == "__main__":
    scalar()
    fourier()

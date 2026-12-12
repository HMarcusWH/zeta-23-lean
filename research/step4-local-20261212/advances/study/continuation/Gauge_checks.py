"""Exact finite controls for selected algebraic steps of Gauge.md. Run with Python 3."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb


def trunc_mul(a, b, d):
    return [sum(a[i] * b[j] for i in range(len(a)) for j in range(len(b))
                if i + j == h) for h in range(d + 1)]


def transfer():
    cases = 0
    for p, h, k, step, j, r in product([3, 5], [1, 2], [4, 6], [2, 4], [0, 1, 2], [1, 2, 3]):
        n = k + (j + 1) * step
        y = lambda i: p ** (h * ((n-k)*i+i*(i-1)))
        # Signed Hecke coefficients. Test extraction on each elementary input.
        poly = [1]
        for a in range(j+1):
            for b in range(step):
                poly = trunc_mul(poly, [1, -(a+1)*p**(h*(n-step+2*b))], r)
        inv = [1]
        for i in range(1, r+1):
            inv.append(-sum(poly[t]*inv[i-t] for t in range(1, i+1)))
        delta = r*2*h*(n+r)
        assert p**delta % y(r) == 0
        for t in range(r+1):
            source = [(-1)**i*y(i)*(i == t) for i in range(r+1)]
            target = trunc_mul(poly, source, r)
            recovered = (-1)**r*(p**delta // y(r))*trunc_mul(inv, target, r)[r]
            assert recovered == (t == r)*p**delta
            cases += 1
    return cases


def shell_charges():
    cases = 0
    for n in range(2, 8):
        for r in range(n+1):
            for J in combinations(range(n), r):
                for b in range(n):
                    for height in range(1, n):
                        charge = lambda side,h: int((side == 1 and h == 1 and b not in J) or
                                                    (side == -1 and b in J))
                        assert charge(1, 1) + charge(-1, height) >= 1
                        assert charge(-1, 1) + charge(1, 1) >= 1
                        assert charge(1, height) + int(b in J) == int(height == 1 or b in J)
                        assert charge(-1, height) - int(b in J) == 0
                        cases += 1
    return cases


def coupling():
    # Only small formal inequalities are tested. Here thick=2, top=1, other=0.
    k, m, x, x1, a = 3, 4, 300, 10**6, 10**10
    cases = 0
    for p, e, c, cp, u, up, inc, incp in product(
            [3, 5, 13], [0, 1, 3, 5], range(3), range(3), [0, 1], [0, 1],
            [0, 10], [0, 10]):
        if not e and c == cp and c in (1, 2):
            continue
        w, wp = [Q(a, x if i == 2 else x1) for i in (c, cp)]
        v = Q(a, p*m)
        t, tp = (c == 1 and not u)*a, (cp == 1 and not up)*a
        z = Q(1, p**e)
        cost = min(t*z, wp+incp+tp) + (w+inc)*z + min((k*w+inc)*z, k*wp+incp)
        compare = 0 if e == 0 else (
            (c == 1)*min(a*z, wp) + (t*tp != 0)*a*z
            + k*min(w*z, wp) - (e == 1 and c == 1 and u)*Q(a, x1))
        assert cost <= compare + 3*v
        cases += 1
    return cases


def fourier():
    cases = 0
    for p in (2, 3, 5, 7):
        # If u fixes the final column, diag(1,p)u diag(1,1/p) mod p
        # has form ((a,b),(0,1)). Test all such reductions and last columns.
        for a, b in product(range(1, p), range(p)):
            outputs = set()
            for y, t in product(range(p), range(1, p)):
                # C has last column (y,t), hence C C^T/t has that column AND row.
                top = ((1+y*y)*pow(t, -1, p)) % p
                assert (top*t-y*y) % p == 1
                y2 = (a*y+b*t) % p
                top2 = ((1+y2*y2)*pow(t, -1, p)) % p
                # Last column of k(y2)^-1 v k(y) is e_last.
                assert ((t*y2-y2*t) % p, (top2*t-y2*y2) % p) == (0, 1)
                outputs.add((y2, t))
                cases += 1
            assert len(outputs) == p*(p-1)
    return cases


def axis_count():
    cases = 0
    for k, a, tops, classes in product(range(2, 9), range(1, 10), [1, 2, 5], [1, 3]):
        per = comb(a+k-1, k-1)
        axis = sum(i*comb(a-i+k-2, k-2) for i in range(a+1))
        count = classes*tops*axis*per**(tops-1)
        assert k*count == classes*per**tops*tops*a
        cases += 1
    return cases


if __name__ == "__main__":
    for check in (transfer, shell_charges, coupling, fourier, axis_count):
        print(check.__name__, check())

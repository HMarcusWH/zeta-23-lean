"""Exact controls for the finite sections. These do not resolve any infinite estimate."""
from fractions import Fraction as Q
from math import comb, factorial
import sympy as sp


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def reciprocal(f, n):
    g = [Q(1, f[0])]
    for j in range(1, n):
        g.append(-sum((f[i] * g[j-i] for i in range(1, min(len(f), j+1))), Q()) / f[0])
    return g


def sections():
    cases = ([1, -2], [1, 0, 4], [1, -4, 4], [1, -1],
             [2, 1, -1, 1], [1, 0, 0, -1], [3, 0, -2], [1, -2, 3, -4, 2])
    count = 0
    for f in cases:
        previous = {}
        for n in range(2, 13):
            g = reciprocal(f, n)
            t = sp.Matrix(n, n-1, lambda i, j: f[i-j] if 0 <= i-j < len(f) else 0)
            proj = sp.eye(n) - t * (t.T*t).inv() * t.T
            total = sum(v*v for v in g)
            for k in range(1, n):
                independent = sum(proj[i, i] for i in range(k))
                check(independent == 1-sum(v*v for v in g[:n-k])/total, 'projection')
                if f == [1, -2]:
                    check(independent > Q(1, 2), 'interior pole')
                # The common polynomial is an ordinary weighted least squares problem.
                m = n-k
                v = sp.diag(*(sp.Rational(min(k, n-i), k) for i in range(n)))
                a = t[:, :m]
                common = 1-(a * (a.T*v*a).inv() * a.T)[0, 0]
                # Equivalently the last k inverse convolution rows annihilate the fit.
                r = sp.Matrix(k, n, lambda i, j: g[m+i-j] if j <= m+i else 0)
                check(r*a == sp.zeros(k, m), 'annihilation')
                dual = (r.T*(r*v.inv()*r.T).inv()*r)[0, 0]
                check(common == dual and independent <= k*common, 'weighted projection')
                check(previous.get(m, 0) <= common <= 1, 'nested averages')
                # A divided-difference array and its inverse transpose.
                raw = a[m:, :] * a[:m, :].inv()
                l = raw[:, ::-1]
                trans = sp.Matrix(m, k, lambda i, j: sum(g[i+b+1]*f[j-b]
                                    for b in range(j+1) if j-b < len(f)))
                check(l == -trans.T, 'rectangular reciprocal identity')
                det = (sp.eye(k)+l*l.T).det()
                l0 = l[:, :-1]
                det0 = (sp.eye(k)+l0*l0.T).det()
                fit = 1-(a * (a.T*a).inv() * a.T)[0, 0]
                check(fit == 1-det0/det and common <= fit, 'determinant increment')
                previous[m] = common
                count += 1
    check(count == 528, 'section count')
    print(count, 'projections, weighted primal/dual pairs and determinant increments verified')


def taper(t):
    if t <= 0:
        return Q(1)
    if t >= 1:
        return Q(0)
    return 1-35*t**4+84*t**5-70*t**6+20*t**7


def boundary():
    count = 0
    for b in (1, 2, 3, 4):
        for m in (24, 48, 96, 192, 384, 768):
            f = [(-1)**i * comb(b, i) for i in range(b+1)]
            g = [Q(comb(j+b-1, b-1)) for j in range(m+20)]
            chi = [taper(3*Q(j, m)-1) for j in range(m+20)]
            q = [v*w for v, w in zip(g, chi)]
            r = [int(j == 0)-sum(f[i]*q[j-i] for i in range(min(j, b)+1))
                 for j in range(m+20)]
            check(all(r[j] == -sum(f[i]*(chi[j-i]-chi[j])*g[j-i]
                                    for i in range(min(j, b)+1))
                      for j in range(1, len(r))), 'reciprocal cancellation')
            check(not any(r[:m//3+1]) and not any(r[2*m//3+b:]), 'taper support')
            for k in (1, 3, 10, 20):
                s = sum(min(k, m+k-j)*r[j]**2 for j in range(m+k))
                check(s == sum(sum(t*t for t in r[:m+k-i]) for i in range(k)), 'weight')
                count += 1
    check(count == 96, 'taper count')
    print(count, 'finite boundary taper and weighted residual checks verified')


def finite_range():
    h, k, steps = 3*10**12, 3*10**23, 10**7
    m = 1+steps*k

    def exp_lower(x):
        return sum(Q(x**j, factorial(j)) for j in range(201))

    check(3*20*k == 2*h*h, 'height')
    check(m < exp_lower(71) and 2*m < exp_lower(72), 'log bounds')
    check(576**2*m < exp_lower(84), 'square root bound')
    check(Q(20*m, h*h)+2+2*(23+15*72)*42 < 6_770_000, 'upper')
    # log 2 = 2 atanh(1/3), all terms positive.
    check((steps-2)*2*(Q(1, 3)+Q(1, 81)) > 6_890_000, 'lower')
    print('Finite range constants verified conditional on the cited analytic estimates')


if __name__ == '__main__':
    finite_range()
    sections()
    boundary()

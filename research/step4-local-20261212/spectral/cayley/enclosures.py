"""Generate rational enclosures for the actual Weil matrices and LDL witnesses."""
from fractions import Fraction as F
from math import factorial, isqrt
import json

P = 10**26
W = 10**7


def ceil(q):
    return -((-q.numerator) // q.denominator)


class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        y = box(other)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = box(other)
        p = [x * z for x in (self.lo, self.hi) for z in (y.lo, y.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def rounded(self):
        return I(F(int(self.lo * P // 1), P), F(ceil(self.hi * P), P))


def box(x):
    return x if isinstance(x, I) else I(x)


def atan_inv(n):
    a = sum(F((-1)**j, n**(2*j+1) * (2*j+1)) for j in range(24))
    return I(a, a + F(1, n**49 * 49))


def log_bounds(x):
    def at(v):
        z = (v - 1) / (v + 1)
        assert 0 < z < 1
        a = 2 * sum(z**k / k for k in range(1, 129, 2))
        return I(a, a + 2*z**129 / (129 * (1-z*z)))
    return I(at(x.lo).lo, at(x.hi).hi).rounded()


def constants():
    pi = (16*atan_inv(5) - 4*atan_inv(239)).rounded()
    log2 = log_bounds(I(2))
    sqrt2 = I(F(isqrt(2*P*P), P), F(isqrt(2*P*P)+1, P))
    m = 2**16
    a = sum(P // k for k in range(1, m+1))
    gamma = I(F(a, P), F(a+m, P)) - 16*log2 - I(F(1, 2*m+2), F(1, 2*m))
    d0 = -gamma - F(1, 2)*pi - 3*log2 - log_bounds(pi)
    a = sum(4*P // (4*k+1)**2 for k in range(m))
    s0 = I(F(a, P), F(a+m, P)) + I(F(1, 4*m+1), F(1, 4*m+1)+F(4,(4*m+1)**2))
    return log2, (log2*sqrt2*F(1, 2)).rounded(), s0.rounded(), d0.rounded()


LOG2, PRIME, S0, D0 = constants()


def sums(n):
    # Bound r = exp(-1/(2n)) and its powers with directed rounding.
    x = F(1, 2*n)
    a = sum((-x)**k/factorial(k) for k in range(24))
    lo, hi = int(a*P // 1), ceil((a+x**24/factorial(24))*P)
    L = 24*n
    u, v = [P], [P]
    for _ in range((4*L+1)*n):
        u.append(u[-1]*lo // P)
        v.append((v[-1]*hi + P-1) // P)
    ans = [S0]
    for j in range(1, n+1):
        a = sum(4*u[(4*k+1)*j] // (4*k+1)**2 for k in range(L))
        b = sum(4*v[(4*k+1)*j] // (4*k+1)**2 for k in range(L))
        ans.append(I(F(a,P), F(b+L,P)+S0.hi*F(v[(4*L+1)*j],P)).rounded())
    return ans


def cosh(x):
    assert 0 <= x <= F(1, 2)
    a = sum(x**k / factorial(k) for k in range(0, 24, 2))
    return I(a, a+2*x**24/factorial(24)).rounded()


def triangle(x):
    lo = 0 if x.lo <= 0 <= x.hi else min(abs(x.lo), abs(x.hi))
    hi = max(abs(x.lo), abs(x.hi))
    return I(max(0, 1-hi), max(0, 1-lo))


def coefficients(n):
    s = sums(n)
    c = 16*n*(cosh(F(1, 2*n))-1)
    out = []
    for j in range(n):
        arch = D0 + 2*n*(s[0]-s[1]) if j == 0 else -n*(s[j-1]-2*s[j]+s[j+1])
        out.append(arch+c*cosh(F(j, 2*n))-PRIME*triangle(n*LOG2-j))
    return out


def cert(row):
    n = len(row)
    mat = [[row[abs(i-j)] for j in range(n)] for i in range(n)]
    l = [[F(int(i==j)) for j in range(n)] for i in range(n)]
    d = []
    for i in range(n):
        d.append(mat[i][i] - sum(l[i][k]**2*d[k] for k in range(i)))
        assert d[-1] > 0
        for j in range(i+1, n):
            l[j][i] = (mat[j][i]-sum(l[i][k]*l[j][k]*d[k] for k in range(i))) / d[i]
    x = [F(0)]*n
    x[-1] = F(1)
    for i in range(n-2, -1, -1):
        x[i] = -sum(l[j][i]*x[j] for j in range(i+1,n))
    wire = lambda a: list(map(str, a))
    proof = dict(hessian=list(map(wire, mat)), lower=list(map(wire, l)),
                 diagonal=wire(d), point=wire(x), multiplier=str(-d[-1]))
    return proof, d


def run(n):
    entries = coefficients(n)
    center = [F(int(((x.lo+x.hi)*W/2 + F(1,2)) // 1), W) for x in entries]
    eps = [max(abs(c-x.lo), abs(c-x.hi)) for x,c in zip(entries,center)]
    shift = F(ceil(W*(eps[0]+2*sum(eps[1:]))), W)
    assert 0 < shift < F(1,100000)
    lo, dl = cert([center[0]-shift]+center[1:])
    hi, du = cert([center[0]+shift]+center[1:])
    piv = [I(l/entries[0].hi, u/entries[0].lo) for l,u in zip(dl,du)]
    hits, joint = [], []
    for j,p in enumerate(piv):
        if 100*p.hi < 49 or 100*p.lo > 68:
            continue
        assert 49 < 100*p.lo <= 100*p.hi < 68
        hits.append(j+1)
        if j >= 2:
            errors = [(2-piv[k])*piv[k-1]-1 for k in (j,j-1)]
            if not any(100*e.lo > 1 or 100*e.hi < -1 for e in errors):
                joint.append(j+1)
    assert hits
    return dict(n=n, hits=hits, joint=joint, certificates=[lo,hi])


if __name__ == '__main__':
    print(json.dumps([run(n) for n in range(3,25)]))

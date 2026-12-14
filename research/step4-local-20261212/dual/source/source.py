"""Finite causal Weil calibration. Run python3 -IB source.py /path/to/Encabulator."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial, isqrt
from pathlib import Path
import sys


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


# All real intervals use integer endpoints in units of 2**-288.
BITS = 288
S = 1 << BITS
L = Q(49, 4)
PIN = "bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"
SOURCE_SHA = "0affbbb701a9a1a42546153c6fa35edb1790834ac326dfeca2254200f90152a9"


class I:
    __slots__ = ("l", "h")

    def __init__(self, lo, hi):
        self.l, self.h = lo, hi

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, b):
        b = iv(b)
        return I(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-iv(b))

    def __rsub__(self, b):
        return iv(b) + (-self)

    def __mul__(self, b):
        if type(b) is int:
            return I(self.l*b, self.h*b) if b >= 0 else I(self.h*b, self.l*b)
        b = iv(b)
        p = self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h
        return I(min(p) >> BITS, -((-max(p)) >> BITS))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) is int and b > 0:
            return I(self.l//b, -((-self.h)//b))
        b = iv(b)
        check(b.l > 0, "denominator")
        return self * I(S*S//b.h, -((-S*S)//b.l))

    def __rtruediv__(self, b):
        return iv(b) / self

    def widen(self, r):
        d = iv(abs(r)).h
        return I(self.l-d, self.h+d)

    def overlaps(self, b):
        b = iv(b)
        return max(self.l, b.l) <= min(self.h, b.h)


def iv(x):
    if isinstance(x, I):
        return x
    if type(x) is int:
        return I(x*S, x*S)
    check(isinstance(x, Q), "expected rational")
    p, q = x.numerator*S, x.denominator
    return I(p//q, -((-p)//q))


def atan_series(x, n, bound):
    check(max(abs(x.l), abs(x.h)) <= bound*S, "atan domain")
    x2, a = x*x, iv(0)
    for k in reversed(range(n)):
        a = Q(1, 2*k+1) - x2*a
    return (x*a).widen(bound**(2*n+1)/(2*n+1))


PI = 4*(atan_series(iv(Q(1, 2)), 150, Q(1, 2))
        + atan_series(iv(Q(1, 3)), 100, Q(17, 50)))
W = 2*PI/L
X = iv(L)
FREQ = [W*k for k in range(5)]


def exp_half():
    s = sum((L/2)**j/factorial(j) for j in range(160))
    return iv(s).widen((L/2)**160/factorial(160)/(1-L/322))


EXP = exp_half()
N = (EXP*EXP).l//S
check(N == (EXP*EXP).h//S == 208981, "event endpoint")
check((EXP*EXP).l > N*S and (EXP*EXP).h < (N+1)*S, "strict endpoint")
check(L**4 < N and N+1 < L**5, "derivative order cutoff")


def log_unit(a, b):
    # Return 2 atanh(a/b), 0 <= a/b <= 1/3.
    check(0 <= 3*a <= b and b > 0, "log domain")
    A, B = a*a, b*b
    lo, hi = a*S//b, -((-a*S)//b)
    left = right = 0
    for j in range(1, 201, 2):
        left += lo//j
        right -= (-hi)//j
        lo = lo*A//B
        hi = -((-hi*A)//B)
    return I(2*left, 2*right+1)


check(2*S*9 < 8*201*3**201, "log tail")
LOG2 = log_unit(1, 3)


def log_int(n):
    k = n.bit_length()-1
    d = 1 << k
    return k*LOG2 + log_unit(n-d, n+d)


def log_interval(x):
    check(x.l > 0, "positive log")
    return I(log_int(x.l).l, log_int(x.h).h) - BITS*LOG2


def trig(x):
    # Reduce to [0,1/2]. Taylor coefficient recursion runs on integer endpoints.
    check(0 <= x.l <= x.h <= 8*S, "angle")
    y = x/16
    v = y*y
    a = b = c = d = S
    for k in range(64, 0, -2):
        dc, ds = k*(k-1)*S, k*(k+1)*S
        a, b = S + (-v.h*b)//dc, S - v.l*a//dc
        c, d = S + (-v.h*d)//ds, S - v.l*c//ds
    check(a >= 0 and c >= 0, "positive recurrences")
    co, si = I(a-1, b+1), I(c-1, d+1)*y
    for _ in range(4):
        co, si = co*co-si*si, 2*co*si
    return co, si


check(S < 2**66*factorial(66), "trig tail")


def mul(z, w):
    a, b = z
    x, y = w
    return a*x-b*y, a*y+b*x


def inv(z):
    x, y = z
    d = x*x+y*y
    return x/d, -y/d


def plus(z, w):
    return z[0]+w[0], z[1]+w[1]


def bernoulli(n):
    b = [Q(1)]
    for j in range(1, n+1):
        b.append(-sum(comb(j+1, k)*b[k] for k in range(j))/(j+1))
    return b


BERN = bernoulli(64)


def digamma(t):
    # psi(z) and psi'(z) for z=1/4-it/2, by a complex recurrence to Re z > 96.
    x, y = iv(Q(385, 4)), -t/2
    logz = log_interval(x*x+y*y)/2, atan_series(y/x, 26, Q(1, 64))
    v = inv((x, y))
    v2 = mul(v, v)
    a = b = (iv(0), iv(0))
    for k in range(64, 0, -2):
        a = mul(v2, plus(a, (-BERN[k]/k, 0)))
        b = mul(v2, plus(b, (BERN[k], 0)))
    psi = plus(logz, plus(a, (-v[0]/2, -v[1]/2)))
    tri = plus(mul(v, plus(b, (1, 0))), (v2[0]/2, v2[1]/2))
    error = abs(BERN[64])/96**64
    psi = tuple(p.widen(error/64) for p in psi)
    tri = tuple(p.widen(error/96) for p in tri)
    for j in range(96):
        v = inv((iv(j+Q(1, 4)), y))
        psi = plus(psi, (-v[0], -v[1]))
        tri = plus(tri, mul(v, v))
    return psi, tri


def gamma_coeff(t):
    psi, tri = digamma(t)
    a = X*(psi[0]-log_interval(PI)) + tri[0]/2
    b = psi[1]
    # Finite correlation length correction to the whole half-line transform.
    step = 1/(EXP*EXP*EXP*EXP)
    e = 1/EXP
    for n in range(10):
        w = inv((iv(2*n+Q(1, 2)), -t))
        a -= 2*e*mul(w, w)[0]
        b += 2*e*w[1]
        e = e*step
    check(2*step.h < S, "gamma tail ratio")
    return a.widen(Q(4*e.h, S)), b.widen(Q(4*e.h, S))


def causal_coeff(t, sign):
    # Integral of exp(sign*x/2) times the two correlation basis functions.
    w = inv((iv(Q(-sign, 2)), -t))
    d = 1-(EXP if sign == 1 else 1/EXP)
    return X*w[0]-d*mul(w, w)[0], d*w[1]


def delays():
    # Invert the triangular shift sum, without a prime or prime-power sieve.
    mu = [0]*(N+1)
    mu[1] = 1
    for d in range(1, N+1):
        u = mu[d]
        if u:
            for n in range(2*d, N+1, d):
                mu[n] -= u
    num, den = [1]*(N+1), [1]*(N+1)
    for d in range(1, N+1):
        u = mu[d]
        check(-1 <= u <= 1, "inverse coefficient")
        if u:
            p = num if u == 1 else den
            for k in range(2, N//d+1):
                p[k*d] *= k
    result = []
    for n in range(2, N+1):
        a, r = divmod(num[n], den[n])
        check(r == 0 and a >= 1, "commutator log argument")
        if a != 1:
            k, t = 0, n
            while t % a == 0:
                t //= a
                k += 1
            check(t == 1, "event representation")
            result.append((n, a, k))
    return result


def event_hash(events):
    h = sha256()
    for n, a, k in events:
        h.update(f"{n} {a} {k}\n".encode("ascii"))
    return h.hexdigest()


def prime_coeff(events):
    # Project only after the shift product and its inverse have been simplified.
    sums = [(iv(0), iv(0)) for _ in FREQ]
    for n, a, k in events:
        t = log_int(n)
        check(0 < t.l <= t.h < X.l, "delay outside support")
        q = isqrt(n*S*S)
        weight = (t/k)/I(q, q+1)
        z = trig(W*t)
        h = (iv(1), iv(0))
        one = []
        for m in range(5):
            if m:
                h = mul(h, z)
            item = weight*(X-t)*h[0], weight*h[1]
            sums[m] = plus(sums[m], item)
            one.append(item)
        if n == 2:
            first = one
    return sums, first


def probes():
    # Each row represents r_j(s)=sum c_m (L-s)cos(m W s)+d_m sin(m W s).
    A = {m: -(m*m*W*W+Q(1, 4))*Q((-1)**abs(m)*comb(8, 4+m), 256)
         for m in range(-4, 5)}
    row = [(A[0]*A[0], iv(0))]
    for m in range(1, 5):
        h = sum(A[n]*Q(1, m-n) for n in A if m != n)/W
        row.append((2*A[m]*A[m], -4*A[m]*h))
    rows = []
    for j in range(5):
        rows.append(row)
        row = [(t*t*c, t*t*d-2*t*c) for t, (c, d) in zip(FREQ, row)]
    rows.append([(iv(1), iv(0))]+[(iv(0), iv(0))]*4)
    return rows


def contract(row, values):
    return sum(c*x+d*y for (c, d), (x, y) in zip(row, values, strict=True))


def causal():
    events = delays()
    P, dropped = prime_coeff(events)
    G = [gamma_coeff(t) for t in FREQ]
    plus_k = [causal_coeff(t, 1) for t in FREQ]
    minus_k = [causal_coeff(t, -1) for t in FREQ]
    def evaluate(row):
        g, p, a, b, d = [contract(row, col) for col in (G, P, plus_k, minus_k, dropped)]
        c = p-a+b
        return dict(G=g, P=p, Kplus=a, Kminus=b, C=c, u=g+4*b-2*c,
                    dropped=d, norm2=L*sum(x for x, _ in row))

    def entry(m, n):
        # Symmetrized, normalized autocorrelation of two Fourier modes.
        row = [(iv(0), iv(0))]*5
        if m == n:
            row[abs(m)] = (iv(1/L), iv(0))
        else:
            for k, sign in ((m, -1), (n, 1)):
                if k:
                    y = Q(sign*(1 if k > 0 else -1), m-n)/(2*PI)
                    row[abs(k)] = plus(row[abs(k)], (0, y))
        return evaluate(row)["u"]

    axis = range(-4, 5)
    return events, [evaluate(r) for r in probes()], [[entry(m, n) for n in axis] for m in axis]


def original(repo, events):
    path = repo.resolve()/"companions/discovery/analysis"
    check(sha256((path/"weil_source.py").read_bytes()).hexdigest() == SOURCE_SHA, "source pin")
    sys.path.insert(0, str(path))
    import weil_source as ws
    check(Path(ws.__file__).resolve() == path/"weil_source.py", "source import")
    goal = dict(kind="canonical-weil-source", aperture="49/4")
    answer = ws.verify(goal, ws.propose(goal))
    canonical_events = ws._prime_events(N)
    check(events == canonical_events, "different ordered event lists")
    check(events[:-1] != canonical_events, "omitted last event")
    axis = list(range(-4, 5))
    check(answer["status"] == "established" and answer["indices"] == axis
          and answer["metric"] == "centered Euclidean", "source profile")

    def parse(pair):
        l, h = map(Q, pair)
        check(l <= h, "reference endpoints")
        return I(iv(l).l, iv(h).h)

    H = [[parse(v) for v in row] for row in answer["matrix"]]
    ch = {k: list(map(parse, v)) for k, v in answer["channels"].items()}

    def channel(kind, i, j):
        if i == j:
            return ch[kind+"Diagonal"][abs(i)] + (ch["archScalar"][0] if kind == "arch" else 0)

        def mode(k):
            return iv(0) if not k else ch[kind+"Modes"][abs(k)-1]*(1 if k > 0 else -1)
        return (mode(j)-mode(i))*Q(1, i-j)

    P, G = [[[channel(kind, i, j) for j in axis] for i in axis] for kind in ("prime", "arch")]
    omega = [parse(ws.PI.endpoints())*Q(2*m, 1)/L for m in axis]
    row = [-(t*t+Q(1, 4))*Q((-1)**abs(m)*comb(8, 4+m), 256)
           for m, t in zip(axis, omega)]
    rows = []
    for j in range(5):
        rows.append(row)
        row = [c*t for c, t in zip(row, omega)]
    rows.append([iv(int(m == 0)) for m in axis])

    def form(M, j, k):
        return L*sum(rows[j][r]*x*rows[k][s]
                     for r, line in enumerate(M) for s, x in enumerate(line))

    values = [dict(G=-form(G, j, j), P=form(P, j, j)/2, u=form(H, j, j)) for j in range(6)]
    return answer["ledger"], values, [-form(H, j, j+2) for j in range(3)], H


def show(x, digits):
    # An interval in units 10^(-digits), only when it fits in one such cell.
    l = (x.l*10**digits)//S
    check((x.h*10**digits) <= (l+1)*S, "printed interval straddles a cell")
    return str(l)


def audit(repo):
    events, rows, computed = causal()
    ledger, ref, crosses, matrix = original(repo, events)
    for i in range(9):
        for j in range(9):
            check(computed[i][j].overlaps(matrix[i][j]), f"matrix entry {i} {j}")
            check((computed[i][j].h-computed[i][j].l)*10**70 < S, "matrix width")
    check(ledger["cutoff"] == N and ledger["events"] == len(events) == 18855 and
          ledger["events_sha256"] == event_hash(events), "source event mismatch")
    check(ledger["events_sha256"] != event_hash(events[:-1]), "endpoint ledger control")
    print("Causal source overlap at L=49/4, K=4. Events", len(events), "through", N)
    print("Reference file SHA256", SOURCE_SHA, "as in", PIN)
    print("Ledger", event_hash(events))
    print("Each integer v gives [v,v+1] times the indicated decimal unit.")
    print("probe norm2(1e-24) G(1e-24) Kplus(1e-24) Kminus(1e-24) P(1e-24) C(1e-24) u(1e-60)")
    for i, (x, y) in enumerate(zip(rows, ref, strict=True)):
        for kind in ("G", "P", "u"):
            check(x[kind].overlaps(y[kind]), f"source disagreement {i} {kind}")
        u, a, b = x["u"], x["Kplus"], x["Kminus"]
        check(u.l > 0 and b.l > 0, "energy sign")
        check(all((item.h-item.l)*10**70 < S for item in x.values()), "causal width")
        check((y["u"].h-y["u"].l)*10**40 < S, "reference width")
        for bad in (u+2*x["dropped"], u-4*a, u+4*b, u-2*b, u/L):
            check(not bad.overlaps(y["u"]), "undetected mutation")
        pole_flip = u-4*(a+b)
        check((a+b).overlaps(0) and pole_flip.overlaps(y["u"]) if i < 5
              else not pole_flip.overlaps(y["u"]), "total pole sign control")
        print(i if i < 5 else "constant", *(show(x[key], 24) for key in ("norm2","G","Kplus","Kminus","P","C")),
              show(u, 60))

    print("pair d(1e-65)")
    for j in range(3):
        a, b, c = [v["u"] for v in rows[j:j+3]]
        d = a*c-b*b
        det = ref[j]["u"]*ref[j+2]["u"]-crosses[j]*crosses[j]
        check((-b).overlaps(crosses[j]), "derivative cross term")
        check(d.l > 0 and det.l > 0 and d.overlaps(det), "determinant")
        check((d.h-d.l)*10**70 < S, "causal determinant width")
        print(j, show(d, 65))
    print("PASS 81 matrix entries, 18 channel/energy overlaps, 3 cross terms and 3 positive determinants.")
    print("PASS 30 separated scalar mutations, last-event ledger rejection, constant-mode pole rejection.")
    print("Total pole sign is invisible on all five endpoint-cancelled derivative probes.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -IB source.py /path/to/Encabulator")
    audit(Path(sys.argv[1]))

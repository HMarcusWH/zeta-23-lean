#!/usr/bin/env python3
"""Integer enclosures of Taylor coefficients of (xi'/xi)(s(z)).
All inputs to interval decisions are integers. See Xi.md for the bounds.
"""
import argparse
import json
from fractions import Fraction
from math import comb, factorial, isqrt

DEN = 10**60
BITS = 832
S = 1 << BITS
ZERO = (0, 0, 0)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def up(x, d):
    return -((-x) // d)


# A ball (x,y,r) means |S Re z - x| + |S Im z - y| <= r.
def real(k):
    return k * S, 0, 0


def add(a, b):
    return a[0]+b[0], a[1]+b[1], a[2]+b[2]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1], a[2]+b[2]


def inflate(a, r):
    return a[0], a[1], a[2]+r


def scale(a, k, d=1):
    if d == 1:
        return a[0]*k, a[1]*k, a[2]*abs(k)
    require(d > 0, "denominator")
    return a[0]*k//d, a[1]*k//d, up(a[2]*abs(k), d)+2


def norm1(a):
    return abs(a[0])+abs(a[1])+a[2]


def mul(a, b):
    x, y, r = a
    u, v, t = b
    e = (abs(x)+abs(y))*t + (abs(u)+abs(v)+t)*r
    return (x*u-y*v) >> BITS, (x*v+y*u) >> BITS, (e >> BITS)+3


def inv(a):
    x, y, r = a
    h = max(abs(x), abs(y))
    require(h > r, "inversion not certified")
    d = x*x + y*y
    err = up(2*r*S*S, h*(h-r))
    return x*S*S//d, -y*S*S//d, err+2


def exp_small(a):
    require(norm1(a) <= S, "exp radius")
    n, fact = 0, 1
    while fact < 2*S:
        n += 1
        fact *= n+1
    one = real(1)
    y = one
    for j in range(n, 0, -1):
        y = add(one, scale(mul(a, y), 1, j))
    return inflate(y, 1)


def exp_neg(s0, logd):
    a = scale(mul(s0, logd), -1, 16)
    y = exp_small(a)
    for _ in range(4):
        y = mul(y, y)
    return y


def log1p_small(a):
    require(128*norm1(a) <= S, "log radius")
    n = (BITS+6)//7
    z = a
    y = ZERO
    for j in range(1, n+1):
        y = add(y, scale(z, 1 if j % 2 else -1, j))
        z = mul(z, a)
    return inflate(y, 1)


def atan_recip(d):
    # Alternating arctangent series, d = 5 or 239.
    j, pw = 0, d
    y = 0
    while pw < S:
        term = S//((2*j+1)*pw)
        y += term if j % 2 == 0 else -term
        pw *= d*d
        j += 1
    return y, 0, j+1


def log_ratio(a, b):
    # log(a/b) = 2 atanh((a-b)/(a+b)) for 1 <= a/b <= 2.
    require(0 < b <= a <= 2*b, "log reduction")
    i, j = a-b, a+b
    if i == 0:
        return ZERO
    z = (i*S//j, 0, 1)
    z2 = mul(z, z)
    power = z
    value = ZERO
    # True omitted terms have sum <= 3 / 3^(2n+1).
    n = (BITS+2)//3
    for k in range(n):
        value = add(value, scale(power, 2, 2*k+1))
        power = mul(power, z2)
    return inflate(value, 1)


def logs(N):
    log2 = log_ratio(2, 1)
    out = [None]
    for d in range(1, N+1):
        k = d.bit_length()-1
        out.append(add(scale(log2, k), log_ratio(d, 1 << k)))
    pi = sub(scale(atan_recip(5), 16), scale(atan_recip(239), 4))
    # Bound log(pi / 2) by monotonicity at its two rational endpoints.
    lo = log_ratio(pi[0]-pi[2], 2*S)
    hi = log_ratio(pi[0]+pi[2], 2*S)
    left, right = lo[0]-lo[2], hi[0]+hi[2]
    require(left <= right, "pi bounds")
    return out, add(log2, ((left+right)//2, 0, up(right-left, 2)))


def bernoulli_weights(p):
    B = [Fraction(1)]
    for n in range(1, 2*p+1):
        B.append(-sum(comb(n+1, k)*B[k] for k in range(n))/(n+1))
    return [B[k]/factorial(k) for k in range(2*p+1)]


def accumulate(dst, src, weight):
    for k, z in enumerate(src):
        dst[k] = add(dst[k], scale(z, weight.numerator, weight.denominator))


def reciprocal_jet(c, slope_den, order):
    # Coefficients in t of 1/(c+t/slope_den).
    v = inv(c)
    a = [v]
    for _ in range(order):
        a.append(scale(mul(v, a[-1]), -1, slope_den))
    return a


def power_jet(s0, logd, order):
    # d^(-s0-t)
    a = [exp_neg(s0, logd)]
    for k in range(1, order+1):
        a.append(scale(mul(logd, a[-1]), -1, k))
    return a


def add_remainder(a, top, bottom):
    # Cauchy on the circle |t|=1/4. Factor 2 converts modulus to L1.
    for k, z in enumerate(a):
        a[k] = inflate(z, up((2*S*top) << (2*k), bottom))


def zeta_jet(s0, order, N, p, log, W):
    a = [real(1)] + [ZERO]*order
    for d in range(2, N):
        row = power_jet(s0, log[d], order)
        for k in range(order+1):
            a[k] = add(a[k], row[k])
    bracket = [scale(z, N) for z in reciprocal_jet(sub(s0, real(1)), 1, order)]
    bracket[0] = add(bracket[0], scale(real(1), 1, 2))
    rising = [real(1)] + [ZERO]*order
    for l in range(1, 2*p):
        # (s)_l / N^l in ascending powers of t
        c = add(s0, real(l-1))
        for k in range(order, -1, -1):
            z = mul(c, rising[k])
            rising[k] = scale(add(z, rising[k-1] if k else ZERO), 1, N)
        if l % 2:
            accumulate(bracket, rising, W[l+1])
    v = power_jet(s0, log[N], order)
    for k in range(order+1):
        for j in range(k+1):
            a[k] = add(a[k], mul(v[j], bracket[k-j]))
    add_remainder(a, 8*N*N*factorial(2*p+2), (6*N)**(2*p))
    return a


def digamma_jet(s0, order, N, p, log, W):
    # w = (s0+t)/2. Start at w+N and shift back.
    w0 = scale(s0, 1, 2)
    h = reciprocal_jet(add(w0, real(N)), 2, order)
    a = [add(log[N], log1p_small(scale(w0, 1, N)))]
    for k in range(1, order+1):
        a.append(scale(h[k-1], 1, 2*k))
    for k in range(order+1):
        a[k] = sub(a[k], scale(h[k], 1, 2))
    v = h.copy()
    for l in range(1, 2*p):
        # v <- l*v/(N+w), so v = l!/(N+w)^(l+1).
        for k in range(order+1):
            z = scale(v[k], l)
            if k:
                z = sub(z, scale(v[k-1], 1, 2))
            v[k] = mul(z, h[0])
        if l % 2:
            accumulate(a, v, -W[l+1])
    for d in range(N):
        row = reciprocal_jet(add(w0, real(d)), 2, order)
        for k in range(order+1):
            a[k] = sub(a[k], row[k])
    add_remainder(a, 4*factorial(2*p-1), (6*(N-1))**(2*p))
    return a


def xi_jet(m, order, N, p, log, logpi, W, reflect):
    s0 = (3*S//2, S//m, 1) if m else (3*S//2, 0, 0)
    if reflect:
        s0 = sub(real(1), s0)
    zeta = zeta_jet(s0, order+1, N, p, log, W)
    psi = digamma_jet(s0, order, N, p, log, W)
    zeta_inv = inv(zeta[0])
    ld = []
    for k in range(order+1):
        z = scale(zeta[k+1], k+1)
        for j in range(k):
            z = sub(z, mul(ld[j], zeta[k-j]))
        ld.append(mul(z, zeta_inv))
    d0 = reciprocal_jet(s0, 1, order)
    d1 = reciprocal_jet(sub(s0, real(1)), 1, order)
    psi[0] = sub(psi[0], logpi)
    jet = [add(add(d0[k], d1[k]), add(scale(psi[k], 1, 2), ld[k]))
           for k in range(order+1)]
    if reflect:
        for k in range(0, order+1, 2):
            jet[k] = scale(jet[k], -1)
    return jet


def cell(z, part):
    lo = (z[part]-z[2])*DEN//S
    hi = up((z[part]+z[2])*DEN, S)
    require(hi == lo+1, "insufficient precision or boundary alignment")
    return [lo, hi]


def compute(top, N, p, bits, fixed=False, reflect=False):
    global BITS, S, DEN
    DEN = 10**(90 if fixed else 60)
    require(top >= 1 and N >= 160 and p >= 1 and bits >= 64, "parameters")
    BITS, S = bits, 1 << bits
    log, logpi = logs(N)
    W = bernoulli_weights(p)
    rows = []
    for m in ([0] if fixed else range(1, isqrt(top-1)+2)):
        order = top if fixed else min(m*m, top)
        jet = xi_jet(m, order, N, p, log, logpi, W, reflect)
        const = cell(jet[0], 0)
        for n in range(1 if fixed else (m-1)**2+1, order+1):
            z = ZERO
            for k in range(1, n+1):
                z = add(z, scale(jet[k], comb(n-1, k-1) << k))
            if fixed:
                # The entire function is real on the real axis. All jets are real.
                require(abs(z[1]) <= z[2], "real symmetry")
            rows.append(dict(n=n, m=m, den=DEN, h_re=cell(z, 0),
                             h_im=[0, 0] if fixed else cell(z, 1), h0_re=const))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixed", action="store_true")
    parser.add_argument("--reflect", action="store_true")
    parser.add_argument("--top", type=int)
    parser.add_argument("--N", type=int)
    parser.add_argument("--p", type=int)
    parser.add_argument("--bits", type=int)
    args = parser.parse_args()
    defaults = (256, 448, 224, 2048) if args.fixed else (64, 192, 96, 832)
    if args.reflect:
        defaults = (256, 512, 256, 2304) if args.fixed else (64, 224, 112, 1024)
    config = [d if x is None else x for x, d in zip(
        (args.top, args.N, args.p, args.bits), defaults)]
    data = compute(*config, fixed=args.fixed, reflect=args.reflect)
    print("[\n" + ",\n".join("  " + json.dumps(row) for row in data) + "\n]")

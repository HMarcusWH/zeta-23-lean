"""Recompute the L=100 signed contour from real samples at 2 <= s <= 3.

Requires the external signed-dual contour folder at the revision in Average.md.
Use python -IB interpolate.py /path/to/dual/contour
No writes. Arithmetic uses integers, rational numbers and the existing disk code.
"""
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
from math import comb, factorial
from pathlib import Path
import sys

DIGEST = "6156a7c986fe634829dc7de17e3eee937207d1e75cb3dde6707a0e54981f4f93"
DEGREE = 255
PRECISION = 550
RADIUS = 6
BOUNDARY = 48


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def load(path):
    source = path / "sample.py"
    check(hashlib.sha256(source.read_bytes()).hexdigest() == DIGEST, "source digest")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("signed_contour", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def real_grid(c, d):
    # Euler-accelerated eta at s_j=2+j/d. The geometric progression in j
    # uses one root per integer in the Euler-accelerated Dirichlet polynomial.
    c.S = S = 10**PRECISION
    c.LN2 = c.logratio(1, 3)
    N = 4*PRECISION
    total = tails = 1 << N
    check(total > S, "Euler remainder")
    values = [0]*(d+1)
    eta_err = 1
    for n in range(1, N+1):
        tails -= comb(N, n-1)
        ratio = (-c.logn(n).div(d)).exp()
        check(ratio.y == 0 and 0 <= ratio.x <= S, "phase contractivity")
        if n == 2:
            two_ratio = ratio
        weight = (-1)**(n-1)*tails*S//(total*n*n)
        eta_err += 1+d*(ratio.r+1)
        for j in range(d+1):
            values[j] += weight
            weight = weight*ratio.x//S
    data = []
    error = 0
    two = c.Ball(S//2)
    for j in range(d+1):
        eta = c.Ball(values[j], 0, eta_err)
        H = eta*(1-two).inv()*c.exact(Q(d+j, d))
        check(H.y == 0, "real samples")
        data.append(H.x)
        error = max(error, H.r)
        two = two*two_ratio
    check(error <= 10**15, "real grid error")
    return S, data, error


def polynomial(d, data):
    # The nodes w_j=3/2+j/d have linear factors 2d w - (3d+2j).
    # Common integer denominator, increasing coefficients.
    coeff = [1]
    for j in range(d+1):
        a = 3*d+2*j
        coeff = [-a*coeff[0]] + [2*d*x-a*y for x,y in zip(coeff, coeff[1:])] + [2*d*coeff[-1]]
    out = [0]*(d+1)
    for j, value in enumerate(data):
        factor = value*(-1)**(d-j)*comb(d, j)
        a = 3*d+2*j
        q = 0
        for k in range(d, -1, -1):
            q, rem = divmod(coeff[k+1]+a*q, 2*d)
            check(rem == 0, "synthetic division")
            out[k] += factor*q
        check(-a*q == coeff[0], "root")
    return out, 2**d * factorial(d)


def interpolate(c):
    d, r, B = DEGREE, RADIUS, BOUNDARY
    S, data, err = real_grid(c, d)
    num, den = polynomial(d, data)
    den *= S
    mb = 8*(B+2)**3*(2+factorial(B))*5**B
    analytic = Q(mb*B, B-r)*Q(2*r+5, 2*B-5)**(d+1)
    rounding = Q(err*(d*(2*r+5))**d, S*factorial(d))
    eps = analytic + rounding
    check(eps < Q(1, 10**85), "interpolation error")

    def grid(b, step, count, Y, digits):
        # The contour driver sets its own lower working precision at this point.
        check(b == 5 and c.S == 10**digits, "contour settings")
        scale = c.S
        ring = [c.exact(Q(v*r**k, den)) for k, v in enumerate(num)]
        radius = c.up(eps.numerator*scale, eps.denominator)
        for k in range(count+1):
            w = c.exact(Q(1, 2)+Q(1, b)) + c.I*step*k
            check(c.norm(w.x, w.y)+w.r <= (r-1)*scale, "Cauchy margin")
            z = w.div(r)
            H = ring[-1]
            deriv = c.Ball()
            for a in reversed(ring[:-1]):
                deriv = deriv*z + H
                H = H*z + a
            deriv = deriv.div(r)
            H.r += radius
            deriv.r += radius
            C = (w+c.exact(Q(1, 2))).inv()-deriv*H.inv()
            yield w, C
    return grid


def main():
    directory = Path(sys.argv[1])
    c = load(directory)
    c.symbol_grid = interpolate(c)
    result = c.certify("100", *c.RUNS["100"])
    baseline = next(json.loads(line) for line in (directory/"samples.txt").read_text().splitlines()
                    if json.loads(line)["L"] == "100")
    check(result == baseline, "entire row including all rounded intervals")
    print(json.dumps({"realSamples": DEGREE+1, "inputDecimalPlaces": PRECISION,
                      "sameRecord": True, "interpolationErrorBelow": "1e-85",
                      "result": result}, separators=(",",":")))


if __name__ == "__main__":
    main()

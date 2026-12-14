"""Finite checks for the two-vector Weil determinant, using only synthetic sites.

Run with Python 3 and mpmath 1.3.0. No zeta zeros, external files or random
inputs are used. The output checks formulas, not the infinite zero sum, its
asymptotic estimates or the missing lower bound on the actual source.
"""
from fractions import Fraction as F
from math import comb
import mpmath as mp

mp.mp.dps = 110
counts = {}
tol = mp.mpf("1e-55")


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] = counts.get(label, 0) + 1


def near(label, x, y, error=tol):
    # Scaled error, with an absolute tolerance at zero.
    check(label, abs(x-y) <= error * max(1, abs(x), abs(y)))


def exact_checks():
    # Write z=a+ib for the weighted amplitude before multiplicity,
    # and p^2=u+iv. The three entries are real parts of z, z p^2, z p^4.
    for m in (1, 2, 7):
        for a in map(F, (-2, 0, 3)):
            for b in (F(-5, 7), 0, F(11, 3)):
                for u in (F(-11, 4), 0, F(3, 5)):
                    for v in (0, F(1, 10), F(5, 2)):
                        h0 = 4*m*a
                        h1 = 4*m*(u*a-v*b)
                        h2 = 4*m*((u*u-v*v)*a-2*u*v*b)
                        check("exact quartet determinant", h0*h2-h1*h1 ==
                              -16*m*m*v*v*(a*a+b*b))

    # Endpoint derivatives vanish up through order 2k-1. Omit the
    # common factor (2 pi i/L)^r in the signed binomial Fourier sum.
    for k in (6, 9, 17, 33):
        for r in range(2*k):
            total = sum((-1 if n % 2 else 1)*comb(2*k, k+n)*n**r
                        for n in range(-k, k+1))
            check("exact vanishing jets", total == 0)


def amp(k, L, w, fast=False):
    """F_g(w)=(1-exp(-wL)) A_g(w), g=(D^2-1/4) sin^(2k)(pi t/L)."""
    h = 2*mp.pi/L
    if fast:
        # Same finite product via gamma quotients for very large k.
        b = mp.j*w/h
        logprod = 2*k*mp.log(h) + sum(mp.loggamma(k+1+s)-mp.loggamma(1+s)
                                      for s in (b, -b))
        scale = mp.exp(mp.loggamma(2*k+1) + 2*k*mp.log(h/2) - logprod)
    else:
        prod = mp.fprod(w*w+(h*n)**2 for n in range(1, k+1))
        scale = mp.factorial(2*k)*(h/2)**(2*k)/prod
    return (w*w-mp.mpf("0.25"))*scale/w


def mode_integral(k, L, w, r):
    # Independent integration of the finite Fourier sum for D^r g.
    def term(n):
        freq = 2*mp.pi*mp.j*n/L
        coeff = (-1 if n % 2 else 1)*comb(2*k, k+n)*mp.power(4, -k)
        return coeff*(freq**2-mp.mpf("0.25"))*freq**r/(w-freq)
    return -mp.expm1(-w*L)*mp.fsum(term(n) for n in range(-k, k+1))


def quartet(p):
    return p, -p, mp.conj(p), -mp.conj(p)


def transforms_and_pairings():
    p = mp.mpc("0.3", "1.7")
    q = mp.mpc("0.17", "3.2")
    for k, L in ((6, 7), (10, 17), (17, 31)):
        L = mp.mpf(L)
        # Direct integral of g using the consecutive sine-power identity.
        def integrand(t):
            s = mp.sin(mp.pi*t/L)
            g = (2*k*(2*k-1)*(mp.pi/L)**2*s**(2*k-2)
                 - ((2*k*mp.pi/L)**2+mp.mpf("0.25"))*s**(2*k))
            return g*mp.exp(-p*t)
        near("direct Laplace integral", mp.quad(integrand, [0, L/2, L]),
             mode_integral(k, L, p, 0))
        single = [(w, 3) for w in quartet(p)]
        all_sites = single + [(w, 2) for w in quartet(q)] + [(mp.mpc(0, 3), 1), (mp.mpc(0, -3), 1)]
        values = {}
        for w, _ in all_sites:
            w = mp.mpc(w)
            a = amp(k, L, w)
            near("gamma product", amp(k, L, w, True), a)
            for r in range(5):
                values[w, r] = mode_integral(k, L, w, r)
                near("Fourier vs product and derivatives", values[w, r],
                     -mp.expm1(-w*L)*w**r*a)

        for sites in (single, all_sites):
            def W(r, s):
                return mp.fsum(m*values[w, r]*mp.conj(values[-mp.conj(w), s])
                               for w, m in sites)
            a, b, d = W(0, 0), W(0, 2), W(2, 2)
            near("Hankel moment", d, W(0, 4))
            near("derivative sign", b, -W(1, 1))
            near("real symmetry", b, W(2, 0))
            det = a*d-abs(b)**2
            near("signed determinant", det, a*d-W(1, 1)**2)
            if sites is single:
                z = (mp.exp(p*L)+mp.exp(-p*L)-2)*amp(k, L, p)**2
                near("direct single-quartet determinant", det,
                     -16*3**2*mp.im(p*p)**2*abs(z)**2)


def rate(w, c):
    # Real part of the continuous primitive of log(w^2+(2 pi t)^2).
    v = 2*mp.pi*c
    integral = c*mp.log(abs(w*w+v*v))-2*c+mp.re(w*mp.atan(v/w))/mp.pi
    return mp.re(w)+4*c*(mp.log(v)-1)-2*integral


def drift():
    # Construct equal limiting rates at c0, with unequal slopes. Both
    # representatives have positive real part below 1/2.
    j = 100
    c0 = mp.mpf(1)/j
    p = mp.mpc("0.32", 4)
    d = mp.findroot(lambda d: rate(mp.mpc(d, 7), c0)-rate(p, c0),
                    (mp.mpf(".33"), mp.mpf(".36")))
    q = mp.mpc(d, 7)
    near("tied front", rate(q, c0), rate(p, c0))
    check("positive synthetic front", 0 < d < mp.mpf(".5") and rate(p, c0) > 0)
    for w in (p, q):
        ref = mp.quad(lambda x: mp.log(abs(w*w+(2*mp.pi*x)**2)), [0, c0])
        near("rate primitive", rate(w, c0),
             mp.re(w)+4*c0*(mp.log(2*mp.pi*c0)-1)-2*ref)
    gap_slope = mp.diff(lambda c: rate(p, c)-rate(q, c), c0)
    check("ordered after drift", gap_slope > 0)

    # Separate derivative-contact fixture, not a simultaneous value tie.
    a, b = mp.mpc(".1", 1), mp.mpc(".25", ".97")
    t = (abs(a)**4-abs(b)**4)/(2*mp.re(b*b-a*a))
    c1 = mp.sqrt(t)/(2*mp.pi)
    fn = lambda c: rate(a, c)-rate(b, c)
    near("equal derivative", mp.diff(fn, c1), 0)
    expected = -16*mp.pi**2*c1*mp.re(a*a-b*b)/abs(a*a+t)**2
    near("second derivative splits", mp.diff(fn, c1, 2), expected)
    check("second derivative nonzero", abs(expected) > mp.mpf("0.1"))
    print("Synthetic fronts at j=100 (equal rate, unequal slope)")
    print("Common rate", mp.nstr(rate(p, c0), 12))
    print("Slope gap", mp.nstr(gap_slope, 12))
    print("L   k   log amplitude ratio / L^(3/4)   log(-det)/(2L)")
    prev = mp.inf
    for n in (10, 30, 100, 300, 1000, 10000, 100000):
        L = n**4
        k = (L+j-1)//j+n**3  # exact ceil(L/j + L^(3/4))
        c = mp.mpf(k)/L

        def z(w):
            return -mp.expm1(w*L)*mp.expm1(-w*L)*amp(k, L, w, True)**2
        zp, zq = z(p), z(q)
        gap = mp.log(abs(zp/zq))/n**3
        check("dominance after drift", gap > 0 and abs(gap-gap_slope) < prev)
        prev = abs(gap-gap_slope)
        for w, zz in ((p, zp), (q, zq)):
            check("log amplitude on finite fixture",
                  abs(mp.log(abs(zz))-L*rate(w, c)) < 5*mp.log(L))

        # Sum the original W products over two quartets and one line pair.
        # Linear first convention, scaled by the winning modulus.
        def moment(r):
            entries = []
            for v, m in ((p, 2), (q, 3), (mp.mpc(0, 5), 1)):
                for w in (quartet(v) if mp.re(v) else (v, -v)):
                    A = -mp.expm1(-w*L)*amp(k, L, w, True)
                    B = -mp.expm1(w*L)*amp(k, L, -w, True)
                    entries.append(m*A*B*w**(2*r)/abs(zp))
            return mp.fsum(entries)
        h0, h1, h2 = (moment(r) for r in range(3))
        det = h0*h2-h1*h1
        near("mixed determinant, normalized", det,
             -16*2**2*mp.im(p*p)**2, mp.mpf("1e-40"))
        check("negative determinant", mp.re(det) < 0)
        observed = (mp.log(-mp.re(det))/2+mp.log(abs(zp)))/L
        print(L, k, mp.nstr(gap, 12), mp.nstr(observed, 12))


if __name__ == "__main__":
    print("Synthetic finite diagnostics | mpmath", mp.__version__, "| precision", mp.mp.dps)
    exact_checks()
    transforms_and_pairings()
    drift()
    print()
    for name in sorted(counts):
        print(name, counts[name])
    print("PASS", sum(counts.values()), "checks")
    print("No conclusion about the actual zeta determinant or RH.")

"""Verify three ordinate brackets, separation, Gram floor and strict range.

Usage: python3 -IB strict.py /path/to/Encabulator /fresh/output/path
Requires the checkout in Orders.md and Node. All Python calculations use
integers or rational arithmetic. The analytic error bounds are in Strict.md.
"""
from fractions import Fraction as Q
from math import comb, isqrt, gcd
from itertools import combinations
from pathlib import Path
import json
import subprocess
import sys

REV = "e4eb516643ceeae2cd2cce9cced053bfd22baafe"
CENTERS = """
14.1347251417346937904572519835624702707842571156992431756855674601499634298092567649490103931715610127792029715487974367661426914698822545825053632394471377804133812372059705496219558658602005555667258360107737
21.02203963877155499262847959389690277733434052490278175462952040358759858606889079971365851418015141953372547364247589138386506860373132126211882162437574166925654471184407119403130672564622779261488733743555206
25.01085758014568876321379099256282181865954967255799667249654200674509209844164427784023822455806244075047104614905577837829985152273080118813393358267168958722516981043873551292849372719199462297591267547869663
""".split()
UNIT = 10**240
N = 800


def check(ok):
    if not ok:
        raise ArithmeticError("strict Gram check failed")


def log_ratio(a, b):
    # Return 2 atanh(a/b), scaled by UNIT, with a/b in [0,1/3].
    check(0 <= 3*a <= b and b > 0)
    power = (UNIT*a)//b
    s = 0
    for i in range(260):
        s += power//(2*i+1)
        power = (power*a*a)//(b*b)
    return 2*s


def power_table():
    two = log_ratio(1, 3)
    weight = 2**N
    for n in range(1, N+1):
        m = n.bit_length()-1
        logn = m*two + log_ratio(n-2**m, n+2**m)
        weight -= comb(N, n-1)
        yield logn, isqrt(UNIT**2//n), (-1)**(n-1)*weight


def phase(t, logn):
    # exp(-i t log n), via the exponential series at 1/256 scale.
    z = ((-t.numerator)*logn)//(256*t.denominator)
    check(abs(z) <= UNIT)
    r, i = UNIT, 0
    a, b = r, i
    for k in range(1, 151):
        a, b = (-b*z)//(k*UNIT), (a*z)//(k*UNIT)
        r += a
        i += b
    for _ in range(8):
        r, i = (r*r-i*i)//UNIT, (2*r*i)//UNIT
    return r, i


def eta(t, tab):
    check(14 < t < 26)
    x, y = 0, 0
    for logn, inv, weight in tab:
        r, i = phase(t, logn)
        x += weight*((r*inv)//UNIT)
        y += weight*((i*inv)//UNIT)
    return x//2**N, y//2**N


def brackets(centers):
    tab = list(power_table())
    check(10**18*10**220 < 2**N)
    for t, (a,b) in zip(centers, [(14,15),(21,22),(25,26)], strict=True):
        check(a+Q(1,1000) < t < b-Q(1,1000))
        x,y = eta(t,tab)
        z,w = eta(t+Q(1,10**8),tab)
        check((abs(x)+abs(y))*10**201 < UNIT)
        check(((z-x)**2+(w-y)**2)*10**18 > UNIT**2)
    print("Three eta value and difference checks passed.")


def nonres(centers):
    """Check all three pairs for centers with absolute error <= 10**(-194).

    For 40 <= L <= 10**88 choose B=2**k <= L <= 2B. Write n,m for
    the nearest integers to gamma_i L/(2 pi), gamma_j L/(2 pi), i<j.
    Since 14 < gamma_i < gamma_j < 26, 0 < n < 9B < q/2. For the
    checked reduced p/q and r=gamma_j/gamma_i, |m-nr| >= 1/q-n/q**2
    > 1/(220000 B). But |1-exp(2 pi i t)| >= 4 dist(t,Z). Two phases
    below 1/(200000 L) would give |m-nr| < (1+r)/(800000 L)
    < 3/(800000 B), a contradiction. This covers 1/(10**8 L) too.
    Return the count of certificates and the ceiling of the largest q/B.
    """
    if len(centers) != 3 or not all(isinstance(x, Q) for x in centers):
        raise TypeError("expected three Q centers")
    err = Q(1, 10**194)
    count = worst = 0
    for x, y in combinations(sorted(centers), 2):
        if not 14 < x-err < x+err < y-err < y+err < 26:
            raise ValueError("ordinate intervals out of range or overlapping")
        lo, hi = (y-err)/(x+err), (y+err)/(x-err)
        a, b = (y/x).as_integer_ratio()
        P, D, p, q = 0, 1, 1, 0
        for k in range(5, 293):
            B = 1 << k
            while q < 20*B:
                if not b:
                    raise ArithmeticError("continued fraction exhausted")
                c, rem = divmod(a, b)
                a, b = b, rem
                P, D, p, q = p, q, P+c*p, D+c*q
            if not (20*B <= q <= 110000*B and gcd(p, q) == 1
                    and p*q-1 <= lo*q*q <= hi*q*q <= p*q+1):
                raise ArithmeticError(f"failed ratio certificate at k={k}")
            count += 1
            worst = max(worst, (q+B-1)//B)
    return count, worst


def gram(E, OUT):
    """Save gram.json, check the exact certificate, and return its path.

    G is the Gram matrix of rows (1,-a),(1,-b). The top-left entry of
    G-I/100 is 199/100 > 0, so its nonnegative determinant proves G >= I/100.
    The squared box constraints allow either sign of a and b.
    """
    repo, out = Path(E).resolve(), Path(OUT).resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True)
    if head.strip() != REV:
        raise ValueError(f"Expected Encabulator at {REV}")
    subprocess.run(["git", "diff", "--quiet", "HEAD"], cwd=repo, check=True)

    def poly(*terms):
        return [dict(exponents=[i, j], coefficient=str(Q(c)))
                for i, j, c in sorted(terms) if c]

    def const(c):
        return poly((0, 0, c))

    # det(G-I/100) = (b-a)^2 - (2+a^2+b^2)/100 + 1/10000.
    objective = poly((0, 0, Q(-199, 10000)), (2, 0, Q(99, 100)),
                     (1, 1, -2), (0, 2, Q(99, 100)))
    gap = poly((0, 0, -141), (1, 0, -1), (0, 1, 1))
    ge = [poly((0, 0, 676**2), (2, 0, -1)),
          poly((0, 0, 676**2), (0, 2, -1)), gap]
    problem = dict(variables=2, objective=objective, equalities=[],
                   inequalities=[dict(polynomial=g, relation="nonnegative") for g in ge])

    # The gap multiplier is 282 = 16^2+5^2+1. The constant remainder
    # (141^2 - (2+2*676^2)/100 + 1/10000) is a sum of three rational squares.
    witness = dict(kind="lower", value="0", equalityMultipliers=[],
                   remainder=[gap] + [const(Q(x, 100)) for x in (10364, 44, 13)],
                   inequalityMultipliers=[[const(Q(1, 10))], [const(Q(1, 10))],
                                          [const(x) for x in (16, 5, 1)]])
    out.mkdir(parents=True, exist_ok=True)
    record = out / "gram.json"
    record.write_text(json.dumps(dict(problem=problem, witness=witness),
                                 indent=2, sort_keys=True) + "\n", encoding="utf-8")
    script = r"""
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {verifySemialgebraicBound as verify} from "./companions/proof-runtime/domains/ideal.mjs";
const {problem:p,witness:w} = JSON.parse(readFileSync(process.argv[1],"utf8"));
assert.equal(verify(p,w),true);
assert.equal(verify(p,{...w,value:"1/10000"}),false);
for (let i=0;i<w.remainder.length;i++)
  assert.equal(verify(p,{...w,remainder:w.remainder.filter((_,k)=>i!==k)}),false);
for (let i=0;i<w.inequalityMultipliers.length;i++)
  assert.equal(verify(p,{...w,inequalityMultipliers:w.inequalityMultipliers.map((q,k)=>i===k?[]:q)}),false);
console.log("Gram eigenvalue >= 1/100 verified. 8 modified certificates rejected.");
"""
    subprocess.run(["node", "--input-type=module", "-e", script, str(record)],
                   cwd=repo, check=True)
    return record


def ranges():
    def bounds(x):
        x = Q(x)
        check(0 <= x <= 42)
        s = t = Q(1)
        for k in range(1,151):
            t = t*x/k
            s += t
        return s, s+t*x/151/(1-x/152)

    H = 3*10**12
    check(bounds(41)[1] < 10**18)
    check(bounds(29)[0] > H)
    check(bounds(6)[0] > 256)
    check(bounds(Q('26.1'))[0] > Q(H,14))
    check(bounds(Q('25.45'))[1]**2 < Q(H*H-4,26**2))
    check(bounds(Q('2.303'))[0] > 10)
    check(bounds(Q('3.68'))[1] < 40 < bounds(Q('3.69'))[0])
    check(43*Q('2.303') < Q('99.1') and 88*Q('2.303') < Q('202.7'))
    check(10**88 < 2**293 and 10**43 > 10**42)
    # x<=30, j<=K-2: exponent <= 283+60+15-104.4-(49.6-15)K.
    check(283+60+15-Q('104.4')-(Q('49.6')-15)*10 < 0)
    # 30<=x<=99.1, K>=10^10, use L/2 <= 49.55(K+1).
    check(bounds(30)[0] > 100*10**10)
    check(283+200+50 < Q('.05')*10**10)
    # For L>=10^43, j<sqrt L and x<=202.7, use L/2 <= 101.35(K+1).
    check(283+406+102+Q("52.2")*10**21 < Q(".45")*(10**42//203))
    print("Strict range guards passed for all pairs through 10^43 and the first ceil(sqrt L) through 10^88.")


if __name__ == "__main__":
    centers = list(map(Q,CENTERS))
    brackets(centers)
    count, bound = nonres(centers)
    check(count == 864 and bound == 105410)
    print(f"{count} ratio certificates passed. Maximum ceiling of q/B is {bound}.")
    ranges()
    sys.stdout.flush()
    gram(Path(sys.argv[1]), Path(sys.argv[2]))

"""Reproduce the exact finite interpolation games in Moments.md.

Run python3 -IB moments.py /path/to/Encabulator /fresh/output/path
The LPs concern normalized leading responses. Analytic errors are proved in
the note. No prime enumeration or unknown zero locations enter the games.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import importlib.util
import subprocess
import sys

REV = "bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"


def check(ok):
    if not ok:
        raise ArithmeticError("moment game discrepancy")


def multiply_linear(a, x):
    # Return coefficients of (z-x) A(z), constant term first.
    result = [Q(0)]*(len(a)+1)
    for k, c in enumerate(a):
        result[k] -= x*c
        result[k+1] += c
    return result


def game(verifier, n, length):
    m = n-1
    nodes = [-Q(1, 4)+Q(m+r, m*length) for r in range(n)]
    check(nodes[-1] < 0 and nodes[0] > -1)
    signs = [(-1)**(m-r) for r in range(n)]
    poly = [Q(0)]*n
    dual = []
    for r, x in enumerate(nodes):
        numerator, denominator = [Q(1)], Q(1)
        for t, y in enumerate(nodes):
            if r != t:
                numerator = multiply_linear(numerator, y)
                denominator *= x-y
        check(denominator*signs[r] > 0)
        dual.append(sum(numerator)/abs(denominator))
        poly = [u+v/abs(denominator) for u, v in zip(poly, numerator)]
    rho = 1/sum(poly)
    check(rho*sum(dual) == 1 and min(poly) > 0)
    check(all(sum(dual[i]*signs[i]*x**j for i,x in enumerate(nodes)) == 1
              for j in range(n)))
    point = [rho*c for c in poly]+[rho]+[0]*n
    check(all(sum(point[j]*x**j for j in range(n)) == rho*signs[i]
              for i,x in enumerate(nodes)))
    # Variables are the n coefficients, the upper bound, and n slacks.
    rows = [["1"]*n+["0"]*(n+1)]
    for i,x in enumerate(nodes):
        rows.append([str(-signs[i]*x**j) for j in range(n)]
                    +["1"]+[str(-int(i == j)) for j in range(n)])
    return verifier.goal([0]*n+[1]+[0]*n, rows, ["1"]+["0"]*n, point, rho)


def main():
    root,out = map(lambda x: Path(x).resolve(), sys.argv[1:])
    check(subprocess.check_output(["git","rev-parse","HEAD"], cwd=root,
                                  text=True).strip() == REV)
    subprocess.run(["git","diff","--quiet","HEAD"],cwd=root,check=True)
    spec = importlib.util.spec_from_file_location("zeta_replay",root/"verification/replay_zeta23.py")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    cases = {(n,n*n):game(verifier,n,n*n) for n in range(4,12)}
    out.mkdir(parents=True,exist_ok=False)
    goals,proofs = sha256(),sha256()
    for (n,length),target in cases.items():
        goals.update(verifier.encode(target))
        proofs.update(verifier.replay(out/f"L{length}",target,None,None))
        print("orders",n,"length",length,"minimax",target["value"],flush=True)
    print("Node, Python, optimized Python each accepted",len(cases),
          "goals and rejected",len(cases),"changed goals.")
    print("Concatenated goals SHA256",goals.hexdigest())
    print("Concatenated proofs SHA256",proofs.hexdigest())


if __name__ == "__main__":
    main()

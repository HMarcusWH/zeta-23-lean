#!/usr/bin/env python3
"""Regenerate the two source tables at both independent centers."""
import hashlib
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def check(ok, message):
    if not ok:
        raise ValueError(message)


def verify(fixed):
    name = "fixed.json" if fixed else "xi.json"
    nmax, den = (256, 10**90) if fixed else (64, 10**60)
    data = (HERE / name).read_bytes()
    rows = json.loads(data)
    check(len(rows) == nmax, "number of rows")
    centers = {}
    for n, row in enumerate(rows, 1):
        m = 0 if fixed else 1 + isqrt(n-1)
        check(set(row) == {"n", "m", "den", "h_re", "h_im", "h0_re"}, "keys")
        check((row["n"], row["m"], row["den"]) == (n, m, den), "row index")
        for key in ("h_re", "h_im", "h0_re"):
            a, b = row[key]
            check(type(a) is int and type(b) is int, "endpoint type")
            if fixed and key == "h_im":
                check(a == b == 0, "fixed imaginary coefficient")
            else:
                check(b == a+1, "interval width")
        check(centers.setdefault(m, row["h0_re"]) == row["h0_re"], "constant term")
    print(name, "sha256", hashlib.sha256(data).hexdigest())
    print(nmax, "rows,", len(centers), "centers")
    for reflected in (False, True):
        flags = "-IOB" if reflected else "-IB"
        cmd = [sys.executable, flags, "xi.py"]
        if fixed:
            cmd.append("--fixed")
        if reflected:
            cmd.append("--reflect")
        result = subprocess.run(cmd, cwd=HERE, stdout=subprocess.PIPE, check=True)
        check(result.stdout == data, "replay mismatch")
        print("PASS", " ".join(cmd[1:]))


if __name__ == "__main__":
    print("xi.py sha256", hashlib.sha256((HERE/"xi.py").read_bytes()).hexdigest())
    verify(False)
    verify(True)

"""Finite controls for I19.md, sections 4 and 5. No period comparison is assumed by these tests."""
from math import comb
from fractions import Fraction as F

def require(cond):
    if not cond:
        raise AssertionError("I19 scalar check failed")

def order(p, x):
    if x < 1:
        raise ValueError("positive coefficient required")
    total = 0
    while x % p == 0:
        total += 1
        x //= p
    return total

def check_radius():
    tests, exceptional = 0, 0
    for p in (2, 3, 5, 7, 11):
        for level in range(1, 7):
            N = p**level
            if N < 3 or N > 128:
                continue
            for e in range(1, min(9, N // 3) + 1):
                for depth in range(1, 101):
                    delta = (e*depth + N-1)//N
                    cost = 2*delta - (2 if e == 1 else 1)
                    require(0 <= cost < 2*delta)
                    for j in range(delta + 4):
                        m = N*j//e
                        for i in range(min(m+1, depth)):
                            power = cost - 2*j + m - i
                            if power < 0:
                                require(e == 1 and j == delta and i+1 == depth == m)
                                exceptional += 1
                                power += order(p, comb(m, i))
                            require(power >= 0)
                            tests += 1
    return tests, exceptional

def check_spectral():
    for a1, cap in ((F(1, 10**6), 69), (F(1), 77)):
        eta = a1 + 4 + F(1,1000)
        v = 9 + 2*eta
        require(eta <= F(5001, 1000))
        require(v / (1 - F(1,2))**2 < cap)
        require(v / (1 - F(1,4))**2 < 34)
        require(v / 16 < 2)
    require((1+F(31,1300)) / (1-F(4,1000)) < F(103,100))

if __name__ == "__main__":
    print("Radius coefficients and exceptional coefficients",check_radius())
    check_spectral()
    print("Both rational spectral budgets passed")

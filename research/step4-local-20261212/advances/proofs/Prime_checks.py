"""Finite tests of the identities in Prime.md. Uses SymPy and mpmath.
The prime-power table is truncated. No numerical claim about the infinite
series, its tail, the sieve constants or any zero is made by this program.
"""
from collections import defaultdict
from mpmath import mp
from sympy import factorint, isprime, totient

mp.dps = 60

def require(test):
    if not test:
        raise ArithmeticError("finite-model check failed")

def same(x, y):
    require(abs(x-y) < mp.mpf("1e-48") * (1+abs(x)+abs(y)))

M = 18480
D = 1_000_000
cut = 2**22
require(totient(M) == 3840)
allowed = [d for d in range(9239,2*D+1,M) if d >= D and isprime(d)]
table = []
for n in range(M+1,cut+1,M):
    factors = factorint(n)
    if len(factors) == 1:
        p, e = next(iter(factors.items()))
        table.append((n,p,e,mp.log(p)))
require(any(e > 1 for n,p,e,w in table))
require(len(allowed) >= 5)

def symbol(n,d):
    v = pow(n,(d-1)//2,d)
    require(v in (0,1,d-1))
    return -1 if v == d-1 else v

largest = mp.mpf(0)
for d in allowed:
    data = [(n,w*symbol(n,d)) for n,p,e,w in table]
    for n,p,e,w in table:
        require(symbol(n,d) == symbol(p,d)**e)
        if e % 2 == 0:
            require(1-symbol(n,d) == int(p==d))
        if e == 1:
            require(1-symbol(n,d) == 2*int(symbol(p,d)==-1))
    const = mp.fsum(w/n for n,w in data)
    U = mp.mpf(0)
    # Exact location of the supremum for a finite set of breakpoints.
    # Below D, x(A/x+B)^2 is convex. Above D use convexity in 1/x.
    points = [1,D] + [n for n,w in data]
    for x in points:
        tail = mp.fsum(w/max(n,x) for n,w in data)
        centered = const - mp.fsum(w*(1/mp.mpf(n)-1/mp.mpf(x))
                                   for n,w in data if n <= x)
        same(tail,centered)
        U = max(U,mp.sqrt(min(x,D))*abs(tail))
    running = defaultdict(mp.mpf)
    H = defaultdict(mp.mpf)
    for n,w in data:
        N = 2**((n-1).bit_length()-1)
        require(N<n<=2*N)
        running[N] += w
        H[N] = max(H[N],abs(running[N]))
    envelope = mp.fsum(mp.sqrt(min(N,D))*h/N for N,h in H.items())
    require(U <= envelope*(1+mp.mpf("1e-50")))
    largest = max(largest,U/envelope)
    # Mellin coefficient check for the finite signed model.
    # Integral of x^(-s) log(x)^j/j! from n to infinity by finite expansion.
    def upper(a,n,j):
        return n**(-a)*mp.fsum(mp.log(n)**t/(mp.factorial(t)*a**(j-t+1))
                               for t in range(j+1))
    for v in (0,mp.mpf(4)/7):
        s = 2+mp.j*v
        h = []
        for j in range(7):
            h.append(mp.fsum(w*((upper(s-1,1,j)-upper(s-1,n,j))/n
                                + upper(s,n,j)) for n,w in data))
            require(abs(h[j]) <= U*((mp.mpf(2)/3)**(j+1)+1/mp.sqrt(D)))
            if j >= 2:
                coeff = s*(s-1)*h[j]-(2*s-1)*h[j-1]+h[j-2]
                expected = -mp.fsum(w*n**(-s)*mp.log(n)**j/mp.factorial(j)
                                     for n,w in data)
                same(coeff,expected)

require(mp.exp(mp.mpf(7)/8)/8 < mp.mpf(5)/8)
require(4/mp.e**3 < mp.mpf(5)/8)
require((mp.mpf(31)/30)*max(mp.sqrt(mp.e)/2,2/mp.e) < 1)
print("Allowed primes in block:",len(allowed))
print("Progression prime powers through",cut,":",len(table))
print("Largest finite maximum / dyadic upper:",mp.nstr(largest,12))
print("Checked finite centering, prime powers, all cutoff maxima, Mellin coefficients and truncation ratios.")

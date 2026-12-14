"""Small finite controls for TwistedLetters.md, using only the standard library.

No datum in this script instantiates the global arithmetic. Matrix tests use
finite fields and exact fractions. Signed determinant or price calculations
do not by themselves prove either an index bound or a physical transfer.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product, combinations_with_replacement
from math import factorial, prod

checks = Counter()


def check(label, assertion):
    if not assertion:
        raise ArithmeticError(label)
    checks[label] += 1


def rank(vectors, p):
    b = {}
    for vec in vectors:
        u = [x % p for x in vec]
        for j in sorted(b):
            if u[j]:
                u = [(x-u[j]*y) % p for x, y in zip(u, b[j])]
        if any(u):
            j = next(idx for idx, x in enumerate(u) if x)
            inv = pow(u[j], -1, p)
            b[j] = [(x * inv) % p for x in u]
    return len(b)


def triangular():
    # Shallow variables specialized in the prime field. Different letters
    # have different Vandermonde bases, so every prefix matrix is invertible.
    p = 101
    for r in range(1, 7):
        for k in (2*r, 2*r+1, 3*r+3):
            for R in (2*r+2, 2*r+6):
                entries = [(b, j) for b in range(r) for j in range(b, k-r)]
                h = [min(2*j+1, 2*r) for j in range(k-r)]
                check("matching point count", (sum(h)+r) == 2*len(entries))
                avg = (sum(F(1, p**d) for d in h)+F(r, p))/(2*k)
                check("triangular price", avg <= F(r, k*p)+F(1, p**(2*r)))
                for i in range(R):
                    mat = []
                    for j, height in enumerate(h):
                        for t in range(height):
                            s = (i-t) % R
                            if s % 2 == 0:
                                mat.append([pow(s+1, b, p) if col == j else 0
                                            for b, col in entries])
                    if i % 2:
                        for b in range(r):
                            mat.append([-int(b == a) for a, _ in entries])
                    check("full rank on both parities",
                          len(mat) == rank(mat, p) == len(entries))


def flags():
    for k in range(1, 8):
        for q in (25, 169, 625):
            total = F()
            for pi in permutations(range(k)):
                left = set(range(k))
                sign = (-1)**k
                summand = F(1)
                while left:
                    start = i = left.pop()
                    i = pi[i]
                    m = 1
                    while i != start:
                        left.remove(i)
                        m += 1
                        i = pi[i]
                    sign *= -1
                    summand /= 1-F(1, q**m)
                total += sign*summand
            fraction = (1-F(1, q))**k * total/factorial(k)
            check("flag fraction", fraction * prod((q**i-1)//(q-1)
                                                   for i in range(1, k+1)) == 1)


def excess(P, R, i, b, beta):
    q = P**R
    return sum(F(P**(1+(s-i-1) % R)*beta[b+1-s%2][s] -
                 P**((s-i) % R)*beta[b+s%2][s], q)
               for s in range(R))


def coefficients():
    for P, R, k, r in ((5, 6, 5, 2), (13, 8, 8, 3), (49, 10, 9, 2)):
        q, l = P**R, R//2
        beta = [[(7*b+11*s+3*b*s)%19 for s in range(R)] for b in range(k)]
        # Solve the cyclic recurrence explicitly by forward summation.
        nu = [[sum(F(P**((s-i) % R) * (-1)**s * beta[b][s], q-1)
                   for s in range(R)) for i in range(R)] for b in range(k)]
        sigma = [[2*(P*P-1)*P**(2*(r-1-b)) if b < r and s%2 == 0 else 0
                  for s in range(R)] for b in range(k)]
        for i in range(R):
            for b in range(k-1):
                check("cyclic excess", excess(P,R,i,b,beta) ==
                      (1-F(1,q))*(beta[b+1-i%2][i]-(nu[b][i]-nu[b+1][i])))
                check("threshold translation", excess(P,R,i,b,sigma) <= -int(b+1 == r))
            for s in range(R):
                d = P**((s-i)%R)
                delta = F(1)-F(P**(1+(s-i-1)%R)+d, 2*q)
                u = (1-F(q+1, 2*q))/q
                check("root cost window", F(2,5) <= delta <= F(8,5))
                if i != s:
                    check("root substitution error", delta > d*u and q*d*u > delta)
            x = [F(int(b==r)-int(b==r-1), P**l) for b in range(k)]
            def a(s,d,b):
                return x[b]*F(P**(d+(s-d-i)%R), q)
            score = F()
            for s in range(R):
                for b in range(k):
                    deep = int((s%2==0) == (b>=r))
                    score += beta[b][s]*(-1)**s*a(s,l+deep,b)
                for d in range(l+1):
                    t = (s-d)%R
                    for b, c in product(range(k), repeat=2):
                        v = x[b] if t == i else (x[b]-x[c])*F(P**((t-i)%R),q)
                        check("Frobenius path step",
                              abs(v*P**d-(a(s,d+1,b)-a(s,d,c))) <= F(1,P**l))
            check("Frobenius output score", score == excess(P,R,(i+l)%R,r-1,beta))


def trace_average():
    # Low degrees, nontrivial GL2 x GL1 Levi. Generate the orbit lattice
    # modulo the prime and check the support and trace claims directly.
    p = 11
    entries = [(b,c) for b,c in product(range(3),repeat=2) if (b<2)==(c<2)]
    for d in (1,2,3):
        words = list(product(range(3),repeat=d))
        wi = {w:i for i,w in enumerate(words)}
        wt = (0,-1,1)
        generators = []
        for a,b in ((0,1),(1,0)):
            cols = []
            for v in words:
                out = [0]*len(words)
                for u in product(*[([b,a] if letter==b else [letter]) for letter in v]):
                    out[wi[u]] += 1
                cols.append(out)
            generators.append(cols)
        for coeffs in ((2,1,1),(1,2,1),(1,1,2)):
            generators.append([[prod(coeffs[t] for t in v) * int(u==v)
                                for u in words] for v in words])

        def act(mat, v):
            return [sum(c*t for c,t in zip(row,v)) % p for row in zip(*mat)]

        for threshold in (-1,0,1):
            basis = [[int(v==u) for u in words] for v in words
                     if sum(wt[x] for x in v)>threshold]
            for v in basis:  # list iteration includes appended generators
                for gen in generators:
                    y = act(gen,v)
                    if rank(basis+[y],p)>len(basis):
                        basis.append(y)
            # Complete to a basis of the ambient tensor space and invert.
            dim = len(basis)
            for w in words:
                y = [int(u==w) for u in words]
                if rank(basis+[y],p)>len(basis):
                    basis.append(y)
            n = len(basis)
            inv = [list(row)+[int(i==j) for j in range(n)]
                   for i,row in enumerate(zip(*basis))]
            for i in range(n):
                j = next(j for j in range(i,n) if inv[j][i])
                inv[i],inv[j] = inv[j],inv[i]
                inv[i] = [x*pow(inv[i][i],-1,p)%p for x in inv[i]]
                for j in range(n):
                    if i != j:
                        inv[j] = [(x-inv[j][i]*y)%p for x,y in zip(inv[j],inv[i])]
            inv = [a[n:] for a in inv]
            for mon in combinations_with_replacement(entries,d):
                terms = set(permutations(mon))
                rw = sum(wt[b] for b,_ in mon)
                cw = sum(wt[c] for _,c in mon)
                mat = [[0]*n for _ in words]
                for term in terms:
                    row,col = zip(*term)
                    mat[wi[row]][wi[col]]=pow(len(terms),-1,p)
                trace = 0
                for j,v in enumerate(basis[:dim]):
                    y = act(mat,v)
                    coords = [sum(a*b for a,b in zip(row,y)) % p for row in inv]
                    check("tensor stability", not any(coords[dim:]))
                    trace = (trace+coords[j])%p
                if rw != cw:
                    check("unbalanced trace", trace == 0)
                if rw > threshold:
                    check("high trace", trace == int(all(b==c for b,c in mon)))


if __name__ == "__main__":
    triangular()
    flags()
    coefficients()
    trace_average()
    for name in sorted(checks):
        print(name, checks[name])
    print("PASS", sum(checks.values()), "exact finite checks")
    print("The global source and the actual physical estimate are not tested.")

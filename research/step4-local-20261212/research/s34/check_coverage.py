"""Independent finite tests for Coverage.md. Python 3 and SymPy.
All arithmetic is integral, rational, or cyclotomic by coefficient counts.
No numerical tolerance. No automorphic estimate is inferred from finite data.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from functools import lru_cache

import sympy as sp

counts = Counter()

def check(key, value):
    if not value:
        raise ArithmeticError(key)
    counts[key] += 1

def rank(A,q):
    # Rank by explicit finite-field elimination.
    A = [list(row) for row in A]
    i = 0
    for j in range(len(A[0])):
        p = next((p for p in range(i,len(A)) if A[p][j] % q),None)
        if p is None:
            continue
        A[i],A[p] = A[p],A[i]
        u = pow(A[i][j],-1,q)
        for t in range(i+1,len(A)):
            if not A[t][j]:
                continue
            c = A[t][j]*u % q
            A[t] = [(x-c*y)%q for x,y in zip(A[t],A[i])]
        i += 1
    return i

def jordan(M,q,v=None):
    """Compute conjugate partition by ranks of powers, and height of a vector."""
    n=len(M)
    powers=M
    prev=n
    col=[]
    h=1
    while prev:
        new=rank(powers,q)
        col.append(prev-new)
        if v is not None and rank(list(zip(*powers))+[v],q)==new:
            h+=1
        if not new:
            break
        prev=new
        powers=[[sum(x*y for x,y in zip(row,c))%q for c in zip(*M)] for row in powers]
    return tuple(col),h

def dot(x,y,q):
    return sum(a*b for a,b in zip(x,y))%q

def signed(q, seq):
    """Reduce at a primitive q-th root. Rationality follows if all nonzero bins agree."""
    check("cyclotomic integrality", len(set(seq[1:]))==1)
    return seq[0]-seq[1]

def trans(q,n,cols,h):
    cs=cols+(0,)
    for a in range(len(cs)):
        new=list(cs)
        new[a]+=1
        if a and cs[a]==cs[a-1]:
            continue
        weight=(q**(n-cs[a]) if h>a else 0)
        if a and h>=a:
            weight-=q**(n-cs[a-1])
        yield tuple(x for x in new if x),a+1,weight

@lru_cache(maxsize=None)
def extend(q,n,cols,h,steps):
    if not steps:
        return {cols:1}
    ans=Counter()
    for new,h2,z in trans(q,n,cols,h):
        for target,total in extend(q,n+1,new,h2,steps-1).items():
            ans[target]+=z*total
    return ans

def left(q,m,rho):
    def go(M,s,v,i):
        if i==rho:
            yield M,s
            return
        n=len(M)
        for x in product(range(q),repeat=n):
            yield from go([(0,)+x]+[(0,)+row for row in M],
                          (s+dot(x,v,q))%q,(1,)+(0,)*n,i+1)
    return go([(0,)*m]*m,0,(1,)+(0,)*(m-1),0)

def right(q,M,s,ell,rho):
    if not rho:
        yield M,s
        return
    n=len(M)
    for x in product(range(q),repeat=n):
        yield from right(q,[row+(a,) for row,a in zip(M,x)]+[(0,)*(n+1)],
                         (s+dot(x,ell,q))%q,(0,)*n+(1,),rho-1)

def check_jordan(q,m,rho,slot,brute):
    n=m+rho
    covector=(0,)*(rho+slot)+(1,)+(0,)*(m-slot-1)
    first=defaultdict(lambda:[0]*q)
    joint=defaultdict(lambda:[0]*q)
    complete=defaultdict(lambda:[0]*q)
    bad=Counter()
    totals=Counter()
    for M,s in left(q,m,rho):
        c,h=jordan(list(zip(*M)),q,covector)
        first[c][s]+=1
        joint[c,h][s]+=1
        totals[c]+=1
        if h>1:bad[c]+=1
        if brute:
            for A,phase in right(q,M,s,covector,rho):
                shape,_=jordan(A,q)
                complete[shape][phase]+=1
                counts["explicit two-sided matrices"]+=1
    expected_left=extend(q,m,(m,),1,rho)
    for c in first:
        check("one-sided Jordan sum",signed(q,first[c])==expected_left.get(c,0))
        check("exceptional height count", bad[c]*(q**m-1)<=totals[c]*(q**min(rho,m)-1))
    # For each left type/height the right sums depend only on this pair.
    reduced=Counter()
    for (c,h),bins in joint.items():
        z=signed(q,bins)
        for shape,val in extend(q,n,c,h,rho).items():
            reduced[shape]+=z*val
    if brute:
        for c in complete.keys()|reduced.keys():
            check("two-sided Fourier sum",signed(q,complete[c])==reduced[c])
    r=n+rho
    weighted=F()
    for c,z in reduced.items():
        if c==(r,):
            check("identity class",z==1)
            continue
        d=(r*r-sum(a*a for a in c))//2
        weighted+=F(abs(z),q**d)
    # This intermediate estimate also holds in small groups outside q>=r.
    check("weighted mass bound", weighted<=4*r**(2*rho)*F(q)**(rho-m))
    print("q,m,rho,slot",q,m,rho,slot,"class mass",weighted,"brute",brute)

def sample():
    # A family with repeated ranges, nonorthogonal pairs, zero and full ranges.
    d=4
    eye=sp.eye(d)
    zero=sp.zeros(d)
    e=[eye.col(i) for i in range(d)]
    arrays=[[],[e[0]],[e[1]],[e[0]+e[1],e[2]],[e[2]+2*e[3]],
            [e[1]-2*e[3],e[0]+e[2]],[e[0]],e]
    for n in (5,7,8):
        family=[]
        for a in arrays[:n]:
            if a:
                M=sp.Matrix.hstack(*a)
                family.append(M*(M.T*M).inv()*M.T)
            else:family.append(zero)
        A=eye-sum(family,zero)/n
        powers=[eye]
        for j in range(n):
            powers.append(powers[-1]*A)
        for t in range(n+1):
            total=0
            for subset in combinations(range(n),t):
                M=sum((family[i] for i in subset),zero)
                total+=d-M.rank()
                X=M.nullspace()
                if not X:continue
                Y=sp.Matrix.hstack(*X)
                Z=Y*(Y.T*Y).inv()*Y.T
                for a in range(n-t):
                    check("projection trace comparison",
                          sp.trace(powers[a]*Z*A*Z)<=sp.trace(powers[a+1]*Z))
            check("without-replacement trace bound",
                  sp.Rational(total,comb(n,t))<=sp.trace(powers[t]))
    for x in [F(i,8) for i in range(1,9)]:
        for y in [F(i,8) for i in range(9)]:
            for t in range(2,25):
                check("Taylor bound",(1-y)**t<=(1-x)**t-t*(1-x)**(t-1)*(y-x)+(y-x)**2/x**2)

def scalar():
    b=1000
    e=F(1,b**4)
    check("Gram loss", 3*e+F(1001,1000*b**8)+F(2,b**19)<=4*e)
    check("variance loss",17<=18*(1-4*e)**2)
    check("mean missing fraction",F(1999,1000*b**2)+18*e<=F(2,b*b))
    z=F(999,2999)
    check("logarithm lower",2*sum(z**i/i for i in range(1,15,2))>F(692,1000))
    check("rounding slack",F(8,b**3)<F(2,1000))
    check("group product",F(64*b,1000*b**40)<=F(1,b**30))
    r=10000
    check("vacuum tail",128*r**4<=2**(r//2))
    check("tail monotonicity",(r+1)**8 <= 2*r**8)
    check("Gram condition",F(1,1)/(1-F(1,4))**2 == F(16,9))
    check("physical threshold",F(9,32)>F(1,4) and 72<=2*b*b)


if __name__=="__main__":
    for q,m,rho,slot in ((3,1,1,0),(3,2,1,0),(3,2,1,1),(5,2,1,0),
                          (5,2,1,1),(2,2,2,1),(2,2,2,0)):
        check_jordan(q,m,rho,slot,True)
    for q,m,rho,slot in ((3,3,2,0),(3,3,2,2),(7,4,1,0),(7,4,1,2),(5,5,1,0)):
        check_jordan(q,m,rho,slot,False)
    sample()
    scalar()
    for key in sorted(counts):print(key,counts[key])
    print("PASS. Finite tests only.")

"""Exact discrete-source controls."""
from math import isqrt, comb
from fractions import Fraction as Q
def check(ok):
    if not ok: raise ArithmeticError
M=2048
primes=[p for p in range(2,M+1) if all(p%q for q in range(2,isqrt(p)+1))]
events=sorted((p**k,p,k) for p in primes for k in range(1,12) if p**k<=M)
count=0
for n in range(1,M+1):
    u=1<<(n.bit_length()-1)
    g={}; A={}; D={}; powers={}
    for m,p,k in events:
        if m>n:break
        g[p]=g.get(p,0)+Q(n-m,m)
        if k==1:
            if p**3<=u**2:
                A[p]=Q(n%p,p)-Q(p-1,2*p)
                D[p]=-Q(p+1,2*p)
            else:
                D[p]=Q(n%p,p)-1
        else:powers[p]=powers.get(p,0)+1-Q(n%m,m)
    for p,value in g.items():
        factor=0
        j=n
        while j:
            j//=p
            factor+=j
        check(value==D[p]+A.get(p,0)-powers.get(p,0)+factor)
        count+=1
    check(Q(1,n)-Q(1,n+1)==Q(1,n*(n+1)))
print('Checked G = D + A - Q + S in formal prime log coordinates through',M)
print('coefficient comparisons',count)
for p in primes:
    check(sum(2*r-(p-1) for r in range(p))==0)
    check(sum((2*r-(p-1))**2 for r in range(p))==p*(p*p-1)//3)
for k in range(64,130):
    b=isqrt(k**3)
    check(sum(Q(1,n*(n+1)) for n in range(k,b+1))==Q(1,k)-Q(1,b+1))
print('period and final-cell checks',len(primes),66)
print('PASS')

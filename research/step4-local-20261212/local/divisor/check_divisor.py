"""Finite exact controls for Divisor §§1 and 5, plus arithmetic integral checks."""
from fractions import Fraction as R
from itertools import product
from collections import Counter

count=Counter()
def guard(key,ok):
    if not ok:
        raise ArithmeticError(key)
    count[key]+=1

def prime_towers(N):
    l=[0]*(N+1)
    seen=[False]*(N+1)
    for n in range(2,N+1):
        if not seen[n]:
            for k in range(n,N+1,n):
                seen[k]=True
            j=n
            while j<=N:
                l[j]=n
                j*=n
    return l

def add_div(a):
    s=[0]*len(a)
    for i,c in enumerate(a):
        if i and c:
            for n in range(i,len(a),i):
                s[n]+=c
    return s

def cov(a):
    return [0]+[sum(a[d::d]) for d in range(1,len(a))]

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))

def run(N):
    # Positive formal costs p or 1+p mod 13 replace log p. Linearity in log p
    # means these rational controls also exercise the factorization identity.
    l=prime_towers(N)
    p=[n for n in range(2,N+1) if l[n]==n]
    z=1
    while (z+1)**3<=N:
        z+=1
    q=[j for j in p if j>z]
    edges=[(a,b) for a in q for b in q if a<b and a*b<=N]
    cases=[edges, edges[::2], []]
    if 1<=len(edges)<=7:
        cases=[[row for row,selected in zip(edges,mask) if selected] for mask in product([0,1],repeat=len(edges))]
    for x in (R(N),R(N)+R(1,2)):
        f=[0]+[x/k-1 for k in range(1,N+1)]
        h=[0]+[R(1) for i in range(1,N+1)]
        s=[0]+[int(x/i)-f[i] for i in range(1,N+1)]
        for n in range(2,N+1):
            if l[n]:
                nxt=n*l[n]
                h[n]+= -s[n]+(s[nxt] if nxt<=N else 0)
        g=cov(h)
        guard("ramp positive all rows",min(h)>=0 and all(g[n]>=f[n] for n in range(2,N+1)))
        guard("ramp exact source rows",all(g[n]==f[n] for n in range(2,N+1) if l[n]))
        guard("ramp objective",dot(h,add_div(l))==dot(l,f))
    for edge in cases:
        for mode in range(3):
            # Monotone rational test shapes: flat, reciprocal and a ramp.
            f=[0]+[1 if mode==0 else R(N,n) if mode==1 else N+1-n for n in range(1,N+1)]
            a=[0]+[1+j%13 if j else 0 for j in l[1:]]
            log=add_div(a)
            true=dot(f,a)
            h=[0]*(N+1)
            extra=[0]*(N+1)
            for i,j in edge:
                h[i*j]=f[i*j]
                extra[i]+=f[i*j]
                extra[j]+=f[i*j]
            for i in range(2,N+1):
                if l[i]:
                    nxt=i*l[i]
                    h[i]=f[i]-(f[nxt] if nxt<=N else 0)-extra[i]
            cost=dot(log,[max(-v,0) for v in h])
            rows=[n for n in range(2,N+1) if l[n]]+[i*j for i,j in edge]
            # Independent dual packing. Move costs out of overloaded prime
            # rows into squares and each required distinct semiprime row.
            dual=a[:]
            for i in q:
                if h[i]<0:
                    dual[i]=0
                    if i*i<=N:
                        dual[i*i]+=a[i]
                    for j,k in edge:
                        if i==j or i==k:
                            dual[j*k]+=a[i]
            guard("packing",all(x<=y for x,y in zip(add_div(dual),log)))
            guard("sharp cost",dot(f,dual)==true+cost)
            for rate in [R(0),R(1,3),R(1),R(4,3)]:
                x=[max(v, min(rate,1)*v) for v in h]
                X=cov(x)
                guard("signed cover",all(X[n]>=f[n] for n in rows))
                guard("negative allowance",dot(log,[max(-v,0) for v in x])<=rate*cost)
                guard("attainment",dot(log,x)==true+max(0,(1-rate)*cost))
            if cost:
                count["overloaded examples"]+=1

for n in list(range(2,80))+[83,99,120,165,200,253,357,416,501,800,1024]:
    run(n)
for n in range(1,129):
    c=R(n,100)
    # Exact transition location and positive-lobe integral with c measured
    # in units 1/(2*sqrt(2)). The integral scaled by sqrt(2) is
    # (c^3-3c+2)/6 above the transition.
    guard("transition integral",(c**3-3*c+2)/6==(c-1)**2*(c+2)/6)
for k in sorted(count):
    print(k,count[k])
print("All finite controls passed. No assertion about prime asymptotics is tested.")

# Sign witnesses for the continuous Mobius inverse in Regular.
from math import isqrt
n=45705
mu=[0,1]+[0]*(n-1)
for d in range(1,n+1):
    for k in range(2*d,n+1,d):
        mu[k]-=mu[d]
D=10**8
b=sum((D*mu[d]*(n-d))//d for d in range(1,n+1))
guard("ramp inverse",4*(b+n)<-5*D)
print("G inverse upper at 45705",R(b+n,D))

# log(y)=2*atanh((y-1)/(y+1)), upper tail by geometric comparison.
ub=R(0)
D=10**8
for d in range(1,26):
    a=R(25-d,25+d)
    ell=sum(2*a**(2*k+1)/(2*k+1) for k in range(64))
    tail=2*a**129/(129*(1-a*a))
    z=isqrt(25*D*D//d)
    if mu[d]>0:
        ub+=R(z+1,D)*(ell+tail)
    if mu[d]<0:
        ub-=R(z,D)*ell
guard("Weil inverse",ub < -R(9,5))
print("Weil inverse upper at 25",-((-ub)*D//1),"/",D)
print("Both signs verified.")

"""Directed integer enclosures for ALL averaged moments. CPython 3.12."""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
import json
from arithmetic import (Q, Z, require, product, fac, comb, lograt, growing,
                        verify, cheb, rate, series, add, lru_cache)
ZERO=(0,0)
ONE=(Z,Z)
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
def scale(x,k):return (x[0]*k,x[1]*k) if k>=0 else (x[1]*k,x[0]*k)
def minus(x,y):return plus(x,scale(y,-1))
def times(x,y):return product(*x,*y)
def div(x,k):
    require(k>0,'divisor')
    return (x[0]//k,-(-x[1]//k))
def byq(x,q):return div(scale(x,q.numerator),q.denominator)
def powers(x,n):
    y=[ONE]
    for _ in range(n):y.append(times(y[-1],x))
    return y
def invert(x):
    require(x[0]>0,'positive interval')
    return (Z*Z//x[1],-(-Z*Z//x[0]))

def allmom(N):
    require(N%2==0 and N in (4,6,8,10,12,16),'scale')
    H=4**N
    K=(N-1)//(N.bit_length()-1)+1
    m=(2*N+4)//5
    R=K+N-1
    den,p=verify(m,cheb(m))
    L={1:Q(1)}
    for i in range(2,m+1):L[i]=(-1)**(i-1)*Q(sum(p[i:]),den)
    U=rate(L,H)
    if N<=10:require(U==series(L,H,True),'convolution log')
    A=add((1,U),(-2,{2*i:v for i,v in U.items() if 2*i<=H}))
    B=add((2,{2*i:v for i,v in U.items() if 2*i<=H}),(2,{2:1}))
    def coeff(n):
        return plus(byq(lograt(n,1),A.get(n,Q(0))),byq(lograt(2,1),B.get(n,Q(0))))
    # On a segment, eta(e^-w) is a polynomial in e^-w, scaled here by N!.
    # J_r(k,w) integrates w^r exp(-k w). Use J_0=-exp(-kw)/k for k>0.
    def raw(w,y,poly):
        ws=powers(w,R+1)
        ys=powers(y,N)
        t=[div(scale(ws[r+1],poly[0]),r+1) for r in range(R+1)]
        for k in range(1,N+1):
            if not poly[k]:continue
            u=ZERO
            for r in range(R+1):
                u=div(minus(scale(u,r),times(ws[r],ys[k])),k)
                t[r]=plus(t[r],scale(u,poly[k]))
        return t
    cuts=[]
    poly=[0]*(N+1)
    comp=[ZERO]*(R+1)
    for i in range(N+1):
        a,b=2*N-i,2*N
        z=lograt(b,a)
        y=div(scale(ONE,a),b)
        d=[(-1)**i*comb(N,i)*comb(N,k)*a**(N-k)*(-b)**k for k in range(N+1)]
        poly=[f+g for f,g in zip(poly,d)]
        comp=[minus(x,s) for x,s in zip(comp,raw(z,y,d))]
        cuts.append((Q(a,b),tuple(poly),tuple(comp)))
    require(poly==[fac(N)]+[0]*N,'spline')
    @lru_cache(maxsize=50000)
    def primitive(y):
        if y>=1:return [ZERO]*(R+1)
        w=lograt(y.denominator,y.numerator)
        ys=div(scale(ONE,y.numerator),y.denominator)
        _,pol,c=next(o for o in reversed(cuts) if y<=o[0])
        t=raw(w,ys,pol)
        return [plus(x,s) for x,s in zip(c,t)]
    @lru_cache(maxsize=50000)
    def data(y):
        return powers(lograt(y.denominator,y.numerator),N-1)
    @lru_cache(maxsize=50000)
    def piece(y,d):
        # v = -log y, upper integration limit min(v, log(16N/d)).
        if y>=1:return [ZERO]*(K+1)
        z=data(y)
        F=primitive(max(y,Q(d,16*N)))
        out=[]
        for j in range(K+1):
            t=ZERO
            for r in range(N):
                t=plus(t,scale(times(z[N-1-r],F[j+r]),(-1)**r*comb(N-1,r)))
            out.append(t)
        return out
    def accum(n,e):
        # Nonnegative individual d-integrals increase with v.
        u=[ZERO]*(K+1)
        for d in range(1,min(16*N-1,(H*Z-1)//(n*e[0]))+1):
            lo=piece(Q(d*n*e[1],H*Z),d)
            hi=piece(Q(d*n*e[0],H*Z),d)
            for j in range(K+1):
                t=(max(0,lo[j][0]),hi[j][1])
                require(t[0]<=t[1],'positive integral')
                u[j]=plus(u[j],scale(t,(-1)**(d-1)))
        return u
    h=powers(invert(lograt(16*N,1)),K)
    vals=[growing(N,i) for i in range(N+1)]
    total=[ZERO]*(K+1)
    active=0
    for n in sorted(set(A)|set(B)):
        if n*vals[-1][1]*16*N<H*Z:continue
        active+=1
        g=coeff(n)
        T=[ZERO]*(K+1)
        for i,E in enumerate(vals):
            u=accum(n,E)
            for j in range(K+1):T[j]=plus(T[j],scale(u[j],comb(N,i)*(-1)**i))
        for j,t in enumerate(T):
            z=times(div(scale(t,N**(N//2)),fac(N)*fac(N-1)),h[j])
            w=(max(z[0],0),min(z[1],Z))
            require(w[0]<=w[1],'alternating upper')
            total[j]=plus(total[j],times(g,w))
    D=Z*2**N
    if N>=6:
        old=next(r for r in json.loads((ROOT/'zeroth.json').read_text()) if r['N']==N)
        require(old['den']==D and max(total[0][0],old['total'][0])<=min(total[0][1],old['total'][1]),'independent zero')
    require(all(l<=u and (u-l)*10**(60 if N<=10 else 18)<D for l,u in total),'precision')
    return dict(N=N,H=H,K=K,m=m,active=active,den=D,normalized=[list(z) for z in total])
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        z=allmom(n)
        print(n,z['active'],[round(l/z['den'],10) for l,u in z['normalized']],flush=True)


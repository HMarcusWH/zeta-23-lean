"""Finite line and disk certificate for the alternating Dirichlet series.

All displayed value and derivative components are scaled by U.
The accompanying note gives the analytic remainder bounds.
"""
from math import comb,isqrt
from fractions import Fraction as Q
import json

U=2**96
M=128
def logpart(t):
    return sum(2*t**k/k for k in range(1,100,2))
LOG2=logpart(Q(1,3))
def logq(n):
    b=n.bit_length()-1
    return b*LOG2 + logpart(Q(n-2**b,n+2**b))
def wave(n):
    l=logq(n)
    t=l/1000
    x,y=Q(1),Q(0)
    for k in range(15,0,-1):
        x,y=1+t*y/k,-t*x/k
    return int(l*U),int(x*U),int(y*U)
def data():
    rows=[]
    for n in range(1,M+1):
        # a_n is the binomial tail weight for the Euler-transformed eta.
        l,c,s=wave(n)
        a=sum(comb(M,j) for j in range(n,M+1))
        v=(-1)**(n-1)*(a*isqrt(U*U//n)//2**M)
        d=-(l*v//U)
        rows.append((v,d,c,s))
    return rows

def metrics():
    # z=exp(-it log n).  Sum integer products exactly before rescaling.
    rows=data()
    z=[(U,0)]*M
    margin=None
    for k in range(20001):
        x=y=dx=dy=0
        for i,(v,d,c,s) in enumerate(rows):
            r,t=z[i]
            x+=v*r;y+=v*t;dx+=d*r;dy+=d*t
            z[i]=((r*c-t*s)//U,(r*s+t*c)//U)
        x//=U;y//=U;dx//=U;dy//=U
        if k==14135:
            center=[x,y,dx,dy]
        elif abs(k-14135)>=2:
            gap=2000*max(abs(x),abs(y))-abs(dx)-abs(dy)
            if margin is None or gap<margin[0]:
                margin=(gap,k)
    return dict(scale=U,center=center,min_gap=margin[0],grid_index=margin[1],
                grid_size=20001,skipped=3,terms=M)
def validate(d):
    x,y,dx,dy=d['center']
    if not (d['min_gap']>U and 10000*(abs(x)+abs(y))<6*U and 10*dx>18*U):
        raise ArithmeticError('low zeros certificate')
    return d
if __name__=='__main__':
    print(json.dumps(validate(metrics()),indent=2))

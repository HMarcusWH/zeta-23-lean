"""Python 3 standard library. Pass Window_brackets.txt from Step 4 as the sole argument."""
from bisect import bisect_left as left,bisect_right as right
from pathlib import Path
from math import isqrt
import hashlib,sys

def require(test):
    if not test:
        raise ArithmeticError("failed inequality")

def certify_nodes(path):
    data=Path(path).read_bytes()
    require(hashlib.sha256(data).hexdigest()=="85d7b6ecbd12e5ad0e0ac09ee5415dbab719a44d67d80d66b44f48ccd77c5d5c")
    pairs=[tuple(map(int,t.split())) for t in data.splitlines()]
    require(len(pairs)==74350 and all(b==a+1 and a>=500 for a,b in pairs))
    q=[b for a,b in pairs]
    q=[-i for i in reversed(q)]+q
    require(all(v-u>=2 for u,v in zip(q,q[1:])))
    for r,h in ((9250,111),(65500,137)):
        cnt=max(right(q,u+502)-i for i,u in enumerate(q) if abs(u)<=r*5)
        print("local occupancy",r,cnt)
        require(cnt<=h)
    for R,lo,hi in ((7200,0,2000),(1000,2000,63000)):
        layers=[((R*i//200-6)*5,2*10**10//(2*i+1)) for i in range(1,200)]
        least=min(sum((right(q,y+d)-left(q,y-d))*w for d,w in layers) for y in range(5*lo,5*hi+1,50))
        print("Jensen sum >=",least//10**10,"for radius",R)
        require(least*4*3141 > (17*R*1000+30*4*3141)*10**10)

D=10**30
def small(a,b):
    # 2 atanh((a-b)/(a+b)) by downward integer rounding
    require(b<=a<=2*b)
    u=(a-b)*D//(a+b)
    v=u*u//D
    acc=0
    for j in range(39,-1,-1):
        acc=2*D//(2*j+1)+v*acc//D
    return u*acc//D
def ln(n):
    k=n.bit_length()-1
    return k*small(2,1)+small(n,1<<k)

def schur(length,cap):
    # length in hundredths and cap in hundredths
    M=4096
    Z=10**12
    terms=[]
    require(100*ln(79)>length*D)
    for n in range(2,79):
        p=next(d for d in range(2,n+1) if n%d==0)
        t=n
        while t%p==0:
            t//=p
        if t!=1:continue
        w=Z*Z*(ln(p)+10**9)//(D*isqrt(n*Z**2))+1
        k=M*100*ln(n)//(length*D)
        require(k*length*D < M*100*ln(n) and M*100*(ln(n)+10**9)<(k+1)*length*D)
        if k<M:terms.append((k,w))
    def step(v):
        y=[0]*M
        for k,w in terms:
            for i in range(M-k):
                y[i]+=w*max(v[i+k],v[i+k+1] if i+k+1<M else 0)
                y[i+k]+=w*max(v[i],v[i-1] if i>0 else 0)
        return y
    v=[Z]*M
    for _ in range(40):
        v=[(10*Z*x+y)//(20*Z) for x,y in zip(v,step(v))]
    numer=max((10000*y)//(Z*x)+1 for x,y in zip(v,step(v)))
    print("operator cap /10000",length,numer)
    require(min(v)>0 and numer<=cap*100)

if __name__=="__main__":
    certify_nodes(sys.argv[1])
    schur(425,918)
    schur(435,1000)
    require(ln(63000*7)-ln(44)-10**9 > 921*D//100+4*D//63000)

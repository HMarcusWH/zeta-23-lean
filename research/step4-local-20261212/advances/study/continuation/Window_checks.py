"""Integer checks for the all-cutoff length-four paper. Python 3 + g++ with C++20.
No input data or numerical libraries. --python uses the same recurrence without g++ (slow).
Use --brackets path.txt to write all selected rational bracket endpoints in units of 1/5.
"""
from fractions import Fraction as F
import subprocess, tempfile, argparse
from pathlib import Path
from math import isqrt, factorial
from functools import lru_cache

def check(ok):
    if not ok: raise ArithmeticError("window certificate failed")

S=1<<46
D=10**40
N=16384
T=65000
Q=5
def atan_inv(n):
    return sum((-1)**k*(D//((2*k+1)*n**(2*k+1))) for k in range(50))
PI=16*atan_inv(5)-4*atan_inv(239)
check(314159*D < 100000*PI < 314160*D)
def small_log(a,b):
    # log(a/b), 1<=a/b<=2
    check(b<=a<=2*b)
    u=(a-b)*D//(a+b)
    v=u*u//D
    acc=0
    for j in range(47,-1,-1):
        acc=2*D//(2*j+1)+v*acc//D
    return u*acc//D
LN2=small_log(2,1)
def ln(n):
    m=n.bit_length()-1
    return m*LN2+small_log(n,1<<m)
LQC=ln(Q)+2*LN2+small_log(PI,2*D)
def cis(angle):
    # Reduce to |v|<=1, then Taylor and two squarings.
    u=(angle+PI)%(2*PI)-PI
    u//=4
    a,b=D,0
    for j in range(42,0,-1):
        a,b=D-u*b//(D*j),u*a//(D*j)
    for _ in range(2):
        a,b=(a*a-b*b)//D,2*a*b//D
    return a,b

def data():
    for n in range(1,N+1):
        c,s=cis(-ln(n)//Q)
        yield max(-S,min(S,c*S//D)),max(-S,min(S,s*S//D)),isqrt(S*S//n)
def reference():
    w=list(data())
    a=[(t[2],0) for t in w]
    for k in range(1,Q*T+1):
        a=[((c*x-s*y)//S,(s*x+c*y)//S) for (x,y),(c,s,_) in zip(a,w)]
        if k>=100*Q:
            yield sum(x for x,y in a[:-1]),sum(y for x,y in a[:-1]),*a[-1]
def accelerated():
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'rotate'
        subprocess.run(['g++','-std=c++20','-O3',str(Path(__file__).with_name('rotate.cpp')),'-o',str(exe)],check=True)
        args=''.join('%d %d %d\n'%v for v in data())
        r=subprocess.run([str(exe)],text=True,input=args,capture_output=True,check=True)
        for t in r.stdout.splitlines(): yield tuple(map(int,t.split()))

def find_brackets(rows):
    prev=0
    end=-1
    chosen=[]
    raw=0
    undecided=0
    for k,(x,y,a,b) in enumerate(rows,Q*100):
        # Re(e^i theta0 [sum_{n<N}n^-s + N^-s (1/2 - iN/t)])
        ct,st=cis(k*(ln(k)-LQC-D)//(2*Q)-PI//8)
        val=ct*((2*x+a)*k+2*Q*N*b)-st*((2*y+b)*k-2*Q*N*a)
        sign=0 if 25*abs(val)<=2*k*S*D else (1 if val>0 else -1)
        if sign==0:undecided+=1
        if prev*sign<0:
            raw+=1
            if end<k-1:
                chosen.append(k)
                end=k
        prev=sign
    check(k==T*Q)
    print("uncertified endpoints",undecided,"disjoint sign-change interiors",raw,"spaced brackets",len(chosen))
    check(len(chosen)==74350)
    return chosen

def verify_nodes(nodes):
    # sum log(130000/max(24001,k/5)) for positive and negative nodes
    check(all(b-a>=2 for a,b in zip(nodes,nodes[1:])))
    lower=sum(2*(ln(130000*Q)-ln(max(24001*Q,k))-10**10) for k in nodes)
    print("Jensen sum lower bound",lower//D)
    check(lower>170000*D)
    check(4*130000*1000 < 166000*3141)

def operator_check():
    M=512
    Z=10**12
    a=[]
    bound=0
    for n in range(2,61):
        p=next(d for d in range(2,n+1) if n%d==0)
        t=n
        while t%p==0:t//=p
        if t!=1:continue
        w=Z*Z*(ln(p)+10**10)//(D*isqrt(n*Z**2))+1
        check(w>0)
        bound+=(2 if n<=7 else 1)*w
        if n>54:continue
        k=M*ln(n)//(4*D)
        check(4*k*D<M*(ln(n)-10**10) and M*(ln(n)+10**10)<4*(k+1)*D)
        a.append((k,w))
    check(ln(55)-10**10>4*D)
    check(10*(ln(61)-10**10)>41*D and 20*(ln(8)-10**10)>41*D)
    check(bound<17*Z)
    def step(v):
        y=[0]*M
        for k,w in a:
            for i in range(M-k):
                y[i]+=w*max(v[i+k],v[i+k+1] if i+k+1<M else 0)
                y[i+k]+=w*max(v[i],v[i-1] if i>0 else 0)
        return y
    v=[Z]*M
    for iteration in range(24):
        v=[(8*Z*x+y)//(16*Z) for x,y in zip(v,step(v))]
    check(min(v)>0 and all(10*y<81*Z*x for x,y in zip(v,step(v))))
    print("Prime shift caps 8.1 and 17 passed. Upper bound in thousandths:",
          max(1000*y//(Z*x)+1 for x,y in zip(v,step(v))))
    check(10*(ln(24000)-LQC+ln(Q)-10**10)>82*D)
    check(ln(10**10)-LQC+ln(Q)-10**10>20*D)
    # Euler-Maclaurin: s+j bounded by 65041 and sqrt(N) = 128
    ratio=F(65041,6*N)
    error=F(4*128,39)*ratio**40+F(4,6*128)*ratio/(1-ratio**2)
    check(error<F(1,100))
    check(F(128,2*100**2)<F(1,100))
    check(F(4*Q*T*N,S)<F(1,1000))
    check(F(4*Q*T*165,S)<F(1,1000))
    check(3*10**40<factorial(43) and 3*10**40<3**97)
    print("Digamma thresholds, discretization error and Euler-Maclaurin checks passed")


if __name__=="__main__":
    operator_check()
    p=argparse.ArgumentParser()
    p.add_argument('--python',action='store_true')
    p.add_argument('--brackets')
    args=p.parse_args()
    nodes=find_brackets(reference() if args.python else accelerated())
    if args.brackets:
        Path(args.brackets).write_text(''.join(f'{k-1} {k}\n' for k in nodes))
    verify_nodes(nodes)

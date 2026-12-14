"""One coupled 12 by 12 prime response, all 32 vertices. Standard Python, Git and Node."""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
import subprocess
import sys

REV="bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"
PRIMES=[59,131,331,983,3229,79,8101,211,1847,67,6079,571]
S=10**44
D=10**18


def check(ok):
    if not ok:
        raise ArithmeticError("response check failed")


class B:
    def __init__(self,l,r=None):
        self.lo=Q(l)*S//1
        self.hi=-(-Q(l if r is None else r)*S//1)
        check(self.lo<=self.hi)

    @classmethod
    def ticks(cls,a,b):
        z=cls.__new__(cls)
        z.lo,z.hi=a,b
        return z

    def __add__(self,v):
        v=box(v)
        return B.ticks(self.lo+v.lo,self.hi+v.hi)

    __radd__=__add__

    def __neg__(self):
        return B.ticks(-self.hi,-self.lo)

    def __sub__(self,v):
        return self+(-box(v))

    def __rsub__(self,v):
        return box(v)+(-self)

    def __mul__(self,v):
        v=box(v)
        t=(self.lo*v.lo,self.lo*v.hi,self.hi*v.lo,self.hi*v.hi)
        return B.ticks(min(t)//S,-(-max(t)//S))

    __rmul__=__mul__

    def __truediv__(self,v):
        v=box(v)
        if v.hi<0:
            return (-self)/(-v)
        check(v.lo>0)
        return self*B.ticks(S*S//v.hi,-(-S*S//v.lo))

    def __pow__(self,n):
        check(n>=0)
        a=B(1)
        for _ in range(n):
            a=a*self
        return a

    def center(self):
        c=Q(((self.lo+self.hi)*D+S)//(2*S),D)
        check(c-Q(1,D)<=Q(self.lo,S)<=Q(self.hi,S)<=c+Q(1,D))
        return c


def box(v):
    return v if isinstance(v,B) else B(v)


def atan(n):
    v=sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(40))
    return B(v,v+Q(1,81*n**81))


PI=16*atan(5)-4*atan(239)


def logseries(x):
    y=2*sum(x**k/k for k in range(1,96,2))
    return B(y,y+2*x**97/(97*(1-x*x)))


def logp(p):
    k=p.bit_length()-1
    h=1<<k
    return k*logseries(Q(1,3))+logseries(Q(p-h,p+h))


def phase(x):
    x=x/128
    check(5*max(abs(x.lo),abs(x.hi))<=2*S)
    c=B(0)
    s=B(0)
    t=B(1)
    for k in range(40):
        if k%2:
            s=s+(-1)**(k//2)*t
        else:
            c=c+(-1)**(k//2)*t
        t=t*x/(k+1)
    rem=B.ticks(-1,1)
    c,s=c+rem,s+rem
    for _ in range(7):
        c,s=c*c-s*s,2*c*s
    return c,s


def response(L,K,m,p):
    lp=logp(p)
    r=2*PI/L
    ids=list(range(-K,K+1))
    w=[k*r for k in ids]
    f=[Q((-1)**abs(k)*comb(2*K,K+k),4**K)*(-v*v-Q(1,4)) for k,v in zip(ids,w)]
    coeff=[[a*(v**j) for a,v in zip(f,w)] for j in range(m)]
    ans=[B(0) for _ in range(m)]
    h=1
    while True:
        t=lp*h
        if t.lo>L*S:
            break
        check(t.hi<L*S)
        a=isqrt(S*S//(p**h))
        weight=B.ticks(a,a+1)*lp
        trig=[phase(t*v) for v in w]
        for j,c in enumerate(coeff):
            v=B(0)
            for i,(cs,sn) in enumerate(trig):
                v+=(L-t)*c[i]*c[i]*cs
                for k in range(i):
                    v+=2*c[i]*c[k]*(trig[k][1]-sn)/(w[i]-w[k])
            ans[j]+=weight*v
        h+=1
    return ans


def inverse(A):
    n=len(A)
    W=[row+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for k in range(n):
        i=next(i for i in range(k,n) if W[i][k])
        W[i],W[k]=W[k],W[i]
        W[k]=[v/W[k][k] for v in W[k]]
        for j in range(n):
            if k!=j:
                W[j]=[b-W[j][k]*a for a,b in zip(W[k],W[j])]
    return [row[n:] for row in W]


def wire(v):
    return list(map(str,v))


def save(path,data):
    path.write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def main():
    E,out=map(lambda x:Path(x).resolve(),sys.argv[1:])
    check(subprocess.check_output(['git','rev-parse','HEAD'],cwd=E,text=True).strip()==REV)
    subprocess.run(['git','diff','--quiet','HEAD'],cwd=E,check=True)
    out.mkdir(parents=True,exist_ok=False)
    for p in PRIMES:
        check(all(p%a for a in range(2,isqrt(p)+1)))
        check(4*S<logp(p).lo<logp(p).hi<9*S)
    V=[]
    for m,K in [(3,4),(4,5),(5,7)]:
        check(K*logp(m*m).hi<=m*m*S<(K+1)*logp(m*m).lo)
        V.extend(zip(*(response(m*m,K,m,p) for p in PRIMES)))
    A=[[x.center() for x in row] for row in V]
    R=inverse(A)
    G=max(sum(map(abs,row)) for row in R)
    eta=12*G/D
    check(eta<Q(1,10000000))
    width=max(x.hi-x.lo for row in V for x in row)
    save(out/'bounds.json',dict(primes=PRIMES,scale=S,boxes=[[[x.lo,x.hi] for x in row] for row in V],
                                center=list(map(wire,A)),inverse=list(map(wire,R)),eta=str(eta)))
    worst=Q(0)
    peak=Q(0)
    cases=[]
    for i,signs in enumerate(product((-1,1),repeat=5)):
        v=[0]*7+list(signs)
        x=[dot(row,v) for row in R]
        check([dot(row,x) for row in A]==v)
        s=[1 if a>=0 else -1 for a in x]
        rows=[wire([a*u*d for d in (1,-1) for a,u in zip(row,s)]) for row in A]
        P=dict(constraints=rows,rhs=wire(v),objective=['1']*24)
        val=sum(map(abs,x))
        goal=dict(type="linearProgramOptimal",problem=P,point=wire(list(map(abs,x))+[0]*12),value=str(val))
        case=out/str(i)
        case.mkdir()
        save(case/'input.json',P)
        save(case/'goal.json',goal)
        save(case/'changed.json',{**goal,'value':str(val-Q(1,10**9))})
        cases.append(case)
        worst=max(worst,val)
        peak=max(peak,max(map(abs,x)))
    print("G",float(G),"eta",float(eta),"max_width",float(Q(width,S)),
          "worst l1",float(worst),"worst linfty",float(peak),
          "lifted",float(peak/(1-eta)),flush=True)
    subprocess.run(['node',str(Path(__file__).with_name('replay.mjs')),str(E),str(out)],check=True)
    sys.path.insert(0,str(E/'verification'))
    from check_proof_v1 import ReplayError,canonical,read_wire,replay
    for case in cases:
        proof=read_wire(case/'proof.json')
        check(canonical(replay(proof,read_wire(case/'goal.json')))==(case/'goal.json').read_bytes())
        try:
            replay(proof,read_wire(case/'changed.json'))
        except ReplayError as exc:
            check('independently supplied goal differs' in str(exc))
        else:
            raise ValueError('accepted changed goal')
    print("Independent Python accepted 32 and rejected 32.")
    digest=lambda name:sha256(b''.join((c/name).read_bytes() for c in cases)).hexdigest()
    save(out/'summary.json',dict(revision=REV,n=32,goals=digest('goal.json'),proofs=digest('proof.json'),
            width=str(Q(width,S)),norm=str(G),eta=str(eta),worst=str(worst),
            peak=str(peak),lifted=str(peak/(1-eta))))


if __name__=="__main__":
    main()

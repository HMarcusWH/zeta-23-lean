"""Exact coefficient and planted-site tests. See Filter.md for the analytic steps."""
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
from math import comb, factorial
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REV="bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"
T=3*10**12
CUT=25*T*T
def check(ok):
    if not ok: raise ArithmeticError("failed filtered-moment check")

def scale(c,v):
    return min(c*v[0],c*v[1]),max(c*v[0],c*v[1])

def total(v):
    a,b=zip(*v)
    return sum(a),sum(b)

def sq(v):
    l,r=v
    check(l<=r)
    return (0 if l<=0<=r else min(l*l,r*r),max(l*l,r*r))

def mean(v):
    return (v[0]+v[1])/2

def rect(x,y):
    return total([sq(x),sq(y)])

def cells(file,n,units):
    a=json.loads((HERE.parent/'xi'/file).read_bytes())
    check(len(a)==n and all(r['n']==j+1 and r['den']==10**units for j,r in enumerate(a)))
    return [{k:tuple(Q(x,r['den']) for x in r[k]) for k in ('h_re','h_im','h0_re')} for r in a]

def fixed():
    a=cells('fixed.json',256,90)
    check(all(r['h_im']==(0,0) and r['h0_re']==a[0]['h0_re'] for r in a))
    h=[scale(2,a[0]['h0_re'])]+[r['h_re'] for r in a]
    check(h[0][1]<Q(93,1000))
    def moment(k):
        # 200^(k+1)/4^(k+1) times the central difference
        return total(scale(50**(k+1)*(-1)**abs(j)*comb(2*k,k+j),h[abs(j)]) for j in range(-k,k+1))
    u,v=moment(14),moment(15)
    err=Q(11)*(Q(200,T**2)**14)
    check(v[1]+err<Q(93885,100000) and u[0]>err)
    check((v[0]-err)/(u[1]+err)>Q(99605,100000))
    check(Q(99607,100000)**16>Q(93885,100000))
    check(Q(99605,100000)**16+Q(59,100)**16>Q(93885,100000))
    check(14**2+1<200/Q(99607,100000)<200/Q(99605,100000)<Q(142,10)**2+1)
    check(Q(200,325)>Q(59,100))
    check(Q(99605,100000)/100>Q(99,10000))
    print("S15, S16 centers (rounded)",float(mean(u)),float(mean(v)))
    def poly(m):
        # Expand (1-X)^m (1+iX)^m / 4^m directly.
        z=[[0,0] for _ in range(2*m+1)]
        for j in range(m+1):
            for k in range(m+1):
                z[j+k][k%2]+=comb(m,k)*comb(m,j)*(-1)**(j+k//2)
        return [[Q(x,4**m) for x in p] for p in z]
    data=[]
    for m in range(1,16):
        c=poly(m)
        check(sum(abs(x)+abs(y) for x,y in c)<=1)
        x,y=[total(scale(v[l],h[m*m+j]) for j,v in enumerate(c)) for l in (0,1)]
        data.append((x,y,rect(x,y)))
    return data

def tilted():
    a=cells('xi.json',64,60)
    b=[rect(r['h_re'],r['h_im']) for r in a]
    cost=[t[1]/(4*sq(r['h0_re'])[0]) for t,r in zip(b,a,strict=True)]
    check(all(r['h0_re'][0]>0 for r in a))
    check(max(cost)<Q(997,1000)**2)
    plus=[];minus=[]
    for x,y in zip(b,b[1:]):
        if y[0]>x[1]: plus.append(x[1]/y[0])
        else:
            check(y[1]<x[0])
            minus.append(y[1]/x[0])
    print("Tilted ascents and descents",len(plus),len(minus))
    return cost,plus,minus

def exphi(x):
    # For 0<=x<=25, polynomial plus a geometric upper on the remainder.
    check(0<=x<=25)
    p=sum(x**k/Q(factorial(k)) for k in range(121))
    return p+x**121/Q(factorial(121))/(1-x/Q(122))

def uniform():
    check(2*Q(11,100)<Q(23,100))
    check(exphi(Q(25))*2 < Q(52,1000)*T)
    qlow=(1+28*Q(99605,100000)/200)*Q(99605,100000)/400
    qhigh=(1+Q(284,10)*Q(99607,100000)/200)*Q(99607,100000)/400
    check(Q(52,1000)**2<qlow and qhigh<Q(54,1000)**2)
    check((1-Q(28,203))/(1+Q(28,203))<Q(88,100)**2)
    check((1+Q(2,18))/650<(Q(52,1000)*Q(8,10))**2)
    check(Q(22,100)/Q(99,10000)<23 and Q(93,1000)/Q(99,10000)<10)
    r=Q(88,100)**14+10*Q(8,10)**14+23*Q(1,2)**14
    check(r<Q(62,100))
    check(Q(54,1000)*(1+r)/(1-r)<Q(1,4))
    print("Tail relative bound for m>=14 (rounded)",float(r))
    print("Uniform slope n/m up to",CUT)
    return r

def planted():
    # Two equal-modulus quartets at d=1/5 and 2/5, y=30 and sqrt(45023/25).
    # At both positive right sites log |lambda|=atanh(2/V).
    v=Q(22526,5)
    check(v==(1+Q(1,25)+900)*5)
    y2=Q(2,5)*v-1-Q(4,25)
    check(42**2<y2<43**2)
    u=2/v
    rl,rh=Q(443,10**6),Q(445,10**6)
    check(rl<u and u/(1-u*u)<rh)
    # |Q|^2=(1+d^2+y^2+2y)/(2*((1-d)^2+y^2)^2).
    def qsq(d,y,g):
        return (1+d*d+g+2*y)/(2*((1-d)**2+g)**2)
    lo,hi=Q(24,1000),Q(25,1000)
    check(lo**2 < qsq(Q(1,5),30,900)<hi**2)
    check(qsq(Q(1,5),-30,900)<(lo*Q(96,100))**2)
    check(qsq(Q(2,5),43,y2)<(lo*Q(96,100))**2)
    check(2/Q(902)>Q(2,1000))
    check(8*2/Q(900)<Q(18,1000))
    # Other right and reflected left terms plus the entire true signed sum.
    check(lo*(1+4000*rl+(4000*rl)**2/2)>Q(54,1000)/Q(96,100))
    # left ordinate 30, |Q|<=.025 while |lambda|<1.
    check(Q(25,1000)<Q(54,1000))
    check(200*Q(96,100)**4000<Q(1,1000))
    # Growth factors between m and m+1, accounting for the two relative errors.
    a=hi*exphi(8001*rh)*Q(1001,999)
    b=lo*sum((9001*rl)**k/Q(factorial(k)) for k in range(20))*Q(999,1001)
    check(a<Q(9,10) and b>Q(5,4))
    print("Planted raw magnitude ratios, upper at 4000, lower at 4500 (rounded)",float(a),float(b))
    return [Q(9,10), Q(4,5)]

def main():
    e,d=[Path(x).resolve() for x in sys.argv[1:]]
    check(subprocess.check_output(['git','rev-parse','HEAD'],cwd=e,text=True).strip()==REV)
    subprocess.run(['git','diff','--quiet','HEAD'],cwd=e,check=True)
    spec=importlib.util.spec_from_file_location('z23',e/'verification/replay_zeta23.py')
    v=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    data=fixed()
    costs=[b[2][1]/a[2][0] for a,b in zip(data,data[1:])]
    check(max(costs)<Q(13,100)**2)
    print("Fixed transitions",len(costs),"worst squared ratio (rounded)",float(max(costs)))
    t,up,down=tilted()
    r=uniform()
    planted()
    d.mkdir(exist_ok=False,parents=True)
    def save(p,doc):
        p.write_text(json.dumps(doc,sort_keys=True,indent=2)+'\n')
    save(d/'intervals.json',[dict(m=j+1,real=list(map(str,x)),imag=list(map(str,y)),magnitude2=list(map(str,z)))
                             for j,(x,y,z) in enumerate(data)])
    proofs=hashlib.sha256()
    def maximum(key,c,threshold):
        # Equal-scale cost comparisons with a directed 30-place upper.
        n=len(c)
        if n>16:
            for i in range(0,n,16):
                maximum(key+'-'+str(i//16+1),c[i:i+16],threshold)
            return
        costs=[Q(-(-q.numerator*10**30//q.denominator),10**30) for q in c]
        j=costs.index(max(costs))
        check(max(costs)<threshold and min(costs)>=0)
        expected=v.goal([-x for x in costs],[["1"]*n],["1"],
                        [int(k==j) for k in range(n)],-costs[j])
        proofs.update(v.replay(d/key,expected,None,None))
        print(key,n, "maximum upper",str(costs[j]))
    maximum("fixed",costs,Q(13,100)**2)
    maximum("tilted",t,Q(997,1000)**2)
    maximum("ascents",up,Q(1))
    maximum("descents",down,Q(1))
    # Relative perturbations on a rectangle, positive denominator.
    # Convert the largest possible (q + q y)/(1-x) into a linear program.
    # t=1/(1-x), u=x t, v=y t, s1=r t-u, s2=r t-v.
    # The chosen order places the three basic variables first.
    for key,q,err,goal in [('band',Q(54,1000),Q(62,100),Q(1,4)),
                            ('planted-down',Q(89,100),Q(1,1000),Q(9,10)),
                            ('planted-up-reciprocal',Q(79,100),Q(1,1000),Q(4,5))]:
        if key=='planted-down': check(Q(25,1000)*exphi(8001*Q(445,10**6))<q)
        if key=='planted-up-reciprocal':
            check(Q(24,1000)*sum((9001*Q(443,10**6))**k/Q(factorial(k)) for k in range(20))>1/q)
        T0=1/(1-err);X=err*T0
        opt=q*(T0+X)
        check(opt<goal)
        model=v.goal([-q,0,-q,0,0],[['1','-1','0','0','0'],[str(-err),'1','0','1','0'],[str(-err),'0','1','0','1']],['1','0','0'],[T0,X,X,0,0],-opt)
        proofs.update(v.replay(d/key,model,None,None))
        print(key,"ratio certified below",str(goal))
    print('Proof concatenation SHA256',proofs.hexdigest())

if __name__=="__main__":
    main()

"""Rebuild source boxes and independently freeze goals, then replay pinned proofs."""
import argparse
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from source import P, PI, check, exp, source, ZERO, add, scale, sqrt, mul, inv

REV="bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"
HERE=Path(__file__).resolve().parent
SCALE=10**20
EPS=Q(1,SCALE)
CASES=[("main",Q(49,4),[3,4,5,6,12,24,48]),("hold",Q(9),[4,6,12,24,48])]


def save(path,data):
    path.write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")


def mid(v):
    a,b=v
    q=Q((a+b)*SCALE+P,2*P)//1
    c=Q(q,SCALE)
    check(c-EPS<=Q(a,P)<=Q(b,P)<=c+EPS, "radius")
    return c


def wire(v):
    return list(map(str,v))


def dot(v,w):
    return sum(a*b for a,b in zip(v,w))


def l1(v):
    return sum(map(abs,v))


def maxabs(v):
    return max(map(abs,v))


def unit(m,k):
    return [Q(i==k) for i in range(m)]


def sub(v,w):
    return [a-b for a,b in zip(v,w)]


def apply(a,x):
    return [dot(a[:i+1],x[i::-1]) for i in range(len(x))]


def solve(a,x):
    y=[]
    for i,b in enumerate(x):
        y.append((b-dot(a[1:i+1],y[::-1]))/a[0])
    return y


def adj(a,x):
    return apply(a,x[::-1])[::-1]


def back(a,x):
    return solve(a,x[::-1])[::-1]


def missing(a,b,k):
    # A^{-T}(b-r) must have entry k zero. Put r only at k.
    y=back(a,b)
    r=[Q(0)]*len(b)
    if k is not None:
        r[k]=y[k]*a[0]
        y=back(a,sub(b,r))
        check(y[k]==0)
    check(sub(b,adj(a,y))==r)
    return y,r


def model(a,q,b,k,H,beta,y,r):
    m=len(a)
    indices=[i for i in range(m) if i!=k]
    columns=[]
    # Restrict the search order, never the feasible set.
    for i in indices:
        columns.append(([a[i-j] if i>=j else Q(0) for j in range(m)],q[i],beta,y[i],'y'+str(i)))
    for i in ([k] if k is not None else [])+[i for i in range(m) if i!=k]:
        columns.append((unit(m,i),Q(0),H,r[i],'r'+str(i)))
    cols,cost,point,order=[],[],[],[]
    for sign in [1,-1]:
        for col,x,t,z,label in columns:
            u=sign*(-1 if z<0 else 1)
            cols.append(wire([u*e for e in col]))
            cost.append(2*(u*x+t))
            point.append(max(Q(0),u*z))
            order.append(('+' if u>0 else '-')+label)
    problem=dict(objective=wire(cost),constraints=[list(t) for t in zip(*cols)],rhs=wire(b))
    value=2*(dot(q,y)+beta*l1(y)+H*l1(r))
    check(value==dot(cost,point),"value")
    return dict(problem=problem,type="linearProgramOptimal",point=wire(point),value=str(value)),order


def scalar(x):
    return format(float(x),'.12g')


def probe(root,key,L,m,j,a,c,q,bd,records,hidden,variants):
    H=8*(-(-exp(3*L/2)[1]//P)) # integer majorant
    w=8*Q(PI[1],P)/L
    H*= -(-(4*(Q(1,4)+w*w)*w**j)//1)
    i=m//2
    ai=solve(a,unit(m,0))
    kappa=l1(a)*l1(ai)
    amp=l1(ai)/(1-m*EPS*l1(ai))
    check(m*EPS*l1(ai)<Q(1,2))
    check(m*amp*(maxabs(q)+EPS)<H)
    h0=solve(a,q)
    delta=amp*EPS*(1+m*maxabs(h0))
    hfinite=maxabs(h0)+delta
    check(H>maxabs(h0)+EPS*(1+H*m)*l1(ai),"residual threshold")
    bp=adj(c,q)
    short=a[:2]+[Q(0)]*(m-2)
    beta=EPS*(1+H*m)
    check(apply(a,h0)==q)
    for typ,b in [('step',bp),('direct',bd)]:
        er=EPS if typ=='direct' else EPS*(l1(c)+l1(q)+m*EPS)
        base=2*H*m*er
        uncertainty=2*(m*er*hfinite+l1(b)*delta)
        check(uncertainty < Q(1,10**13),"target accuracy")
        for mode,k in [('full',None),('reduced',i),('short',None)]:
            if mode=='short':
                y=back(short,b)
                r=sub(b,adj(a,y))
            else:
                y,r=missing(a,b,k)
            val=2*dot(q,y)
            cost=val+2*H*l1(r)+2*beta*l1(y)+base
            tight=val+2*hfinite*l1(r)+2*EPS*(1+hfinite*m)*l1(y)+2*hfinite*m*er
            if mode=='full':
                check(l1(r)==0 and val==2*dot(b,h0))
                # Stage A source.txt, C column of probe 0, tick = 10^-24.
                if key=='main' and j==0 and m in (5,48):
                    true_lower=2*Q(-114446213330061523764,10**24)
                    check(cost < (Q(-6,100) if m==5 else Q(-1,1000)) < true_lower,
                          "mesh-only control should miss the continuum value")
            tag=f"{key}-{m:02d}-{j}-{typ}-{mode}"
            verified=(m<=6 and mode!='short')
            records.append(dict(name=tag,mesh=m,j=j,source=typ,mode=mode,lp=int(verified),
                           H=H,condition=scalar(kappa),amp=scalar(amp),
                           q_inf=scalar(maxabs(q)),h_inf=scalar(maxabs(h0)),
                           projected_difference=scalar(l1(sub(bp,bd))),
                           pairing=scalar(val),residual_l1=scalar(l1(r)),norm_y=scalar(l1(y)),
                           radius_cost=scalar(base+2*beta*l1(y)),upper=scalar(cost),
                           finite_only=scalar(tight),true_mesh_error=scalar(uncertainty)))
            if not verified:
                continue
            path=root/tag
            path.mkdir()
            goal,order=model(a,q,b,k,H,beta,y,r)
            save(path/'lp.input.json',goal['problem'])
            save(path/'lp.goal.json',goal)
            save(path/'lp.changed.json',{**goal,'value':str(Q(goal['value'])-Q(1,10**9))})
            save(path/'cost.json',dict(order=order,H=H,beta=str(beta),sourceConstant=str(base),
                                       upper=str(cost),pairing=str(val),residual=wire(r),y=wire(y)))
            if mode=='reduced':
                d=solve(a,unit(m,k))
                check(apply(a,d)==unit(m,k) and dot(b,d)!=0)
                check(maxabs(d)==abs(d[k]) and abs(dot(b,d))==l1(r)*maxabs(d))
                first=h0
                second=[u+v for u,v in zip(h0,d)]
                check(max(l1(first),l1(second))<H)
                loss=m*amp*(er+l1(b)*EPS*maxabs(d))
                check(loss<abs(dot(b,d)) and m*(hfinite+amp)<H,"genuine missing direction")
                hidden[tag]=dict(omitted=k,point1=wire(first),point2=wire(second),
                                 change=str(2*dot(b,d)),changeError=str(2*loss))
            if m==6 and typ=='step' and mode=='full':
                for label,(a1,c1) in variants.items():
                    b1=adj(c1,q)
                    y1,r1=missing(a1,b1,None)
                    alt,_=model(a1,q,b1,None,H,beta,y1,r1)
                    check(H>maxabs(solve(a1,q))+beta*l1(solve(a1,unit(m,0))))
                    check(alt['problem']['rhs']!=goal['problem']['rhs'])
                    save(path/(label+'.changed.json'),alt)


def coarsening(data,meshes):
    def overlap(x,y):
        check(x[0]<=y[1] and y[0]<=x[1],"nesting mismatch")
    fine=max(meshes)
    A,C,probes=data[str(fine)]
    count=0
    for m in meshes:
        if m==fine or fine%m:
            continue
        d=fine//m
        w=inv(sqrt(d))
        a,c,rows=data[str(m)]
        for base,f in [(a,A),(c,C)]:
            for k,t in enumerate(base):
                r=ZERO
                for i in range(d):
                    for j in range(d):
                        v=k*d+i-j
                        if v>=0:
                            r=add(r,f[v])
                overlap(t,scale(r,Q(1,d)))
                count+=1
        for coarse,f in zip(rows,probes):
            for row,raw in zip(coarse,f):
                for i,x in enumerate(row):
                    r=ZERO
                    for y in raw[d*i:d*i+d]:
                        r=add(r,y)
                    overlap(x,mul(r,w))
                    count+=1
    return count


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('engine',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    E=args.engine.resolve()
    out=args.output.resolve()
    check(subprocess.check_output(['git','rev-parse','HEAD'],cwd=E,text=True).strip()==REV,"wrong revision")
    subprocess.run(['git','diff','--quiet','HEAD'],cwd=E,check=True)
    out.mkdir(exist_ok=True,parents=True)
    lp=out/'lp'
    lp.mkdir()
    records=[]
    hidden={}
    nested=0
    for key,L,meshes in CASES:
        path=out/(key+'.json')
        data=source(L,meshes)
        path.write_text(json.dumps(data)+'\n')
        data=json.loads(path.read_text())
        print('Replaying source',key,flush=True)
        nested+=coarsening(data,meshes)
        variants={label:[[mid(x) for x in z] for z in data[label]] for label in ('no2','flip')}
        for m in meshes:
            A,C,probes=data[str(m)]
            a,c=[mid(x) for x in A],[mid(x) for x in C]
            for j,(q,b) in enumerate(probes):
                probe(lp,key,L,m,j,a,c,list(map(mid,q)),list(map(mid,b)),records,hidden,variants)
    with (out/'results.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=records[0],lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)
    save(out/'hidden.json',hidden)
    print('Independent targets frozen',len(list(lp.iterdir())),flush=True)
    subprocess.run(['node',str(HERE/'replay.mjs'),str(E),str(lp)],check=True)
    for flags in [[],['-O']]:
        subprocess.run([sys.executable,'-B',*flags,str(HERE/'oracle.py'),str(E),str(lp)],check=True)
    targets=sorted(lp.glob('*/lp.goal.json'))
    proofs=[p.with_name('lp.proof.json') for p in targets]
    def digest(paths):
        state=hashlib.sha256()
        for p in paths:
            state.update(p.read_bytes())
        return state.hexdigest()
    save(out/'summary.json',dict(revision=REV,cases=len(targets),records=len(records),
        missing=len(hidden),coarsenings=nested,node=json.loads((out/'node.json').read_text()),
        inputs='regenerated',
        goal_sha256=digest(targets),proof_sha256=digest(proofs)))
    print((out/'summary.json').read_text())


if __name__=='__main__':
    main()

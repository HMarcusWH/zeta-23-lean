"""Directed integer enclosures of the projected causal source, no float inputs."""
from fractions import Fraction as Q
from math import comb, isqrt

P = 10**44
ZERO = (0,0)
ONE = (P,P)


def check(ok, reason="enclosure failed"):
    if not ok:
        raise ValueError(reason)


def box(x):
    a=Q(x)*P
    return (a//1,-(-a//1))


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def sub(a,b):
    return (a[0]-b[1],a[1]-b[0])


def mul(a,b):
    x,y=a
    z,t=b
    p=x*z,x*t,y*z,y*t
    return min(p)//P,-(-max(p)//P)


def times(a,k):
    return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)


def scale(a,f):
    f=Q(f)
    x,y=times(a,f.numerator)
    return (x//f.denominator,-(-y//f.denominator))


def inv(x):
    check(x[0]>0)
    return (P*P//x[1],-(-P*P//x[0]))


def sqrt(x):
    t=Q(x)*P*P
    lo=isqrt(t//1)
    return lo,lo+1


def exp(x):
    x=Q(x)
    check(0<=x<=20)
    a=t=Q(1)
    for k in range(1,151):
        t=t*x/k
        a+=t
    return box(a)[0],box(a+t*x/151/(1-x/152))[1]


def atan_inv(n):
    v=sum(Q((-1)**k,n**(2*k+1)*(2*k+1)) for k in range(40))
    return box(v)[0],box(v+Q(1,n**81*81))[1]


PI=sub(times(atan_inv(5),16),times(atan_inv(239),4))


def atanh2(a,b):
    # z=a/b <= 1/3. 2 z^97/(97(1-z^2)) is below one tick.
    x=a*P//b
    y=-(-a*P//b)
    u,v=x*x//P,-(-y*y//P)
    l=r=0
    for d in range(1,96,2):
        l+=2*x//d
        r+=-(-2*y//d)
        x,y=x*u//P,-(-y*v//P)
    return (l,r+1)


LOG2=atanh2(1,3)


def log(n):
    k=n.bit_length()-1
    t=1<<k
    return add(atanh2(n-t,n+t),times(LOG2,k))


def plus(a,b):
    return add(a[0],b[0]),add(a[1],b[1])


def minus(a,b):
    return sub(a[0],b[0]),sub(a[1],b[1])


def prod(a,b):
    return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))


def realmul(z,x):
    return mul(z[0],x),mul(z[1],x)


def cinv(z):
    r,i=z
    return realmul((r,times(i,-1)),inv(add(mul(r,r),mul(i,i))))


def phase(theta):
    # exp(i theta) from 40 terms at theta/16 in [0,.4], then four squarings.
    a,b=theta[0]//16,-(-theta[1]//16)
    check(0<=a<=b and 5*b<=2*P)
    c=d=e=f=0
    u=v=P
    for j in range(40):
        if j & 2:
            l,r=-v,-u
        else:
            l,r=u,v
        if j & 1:
            e+=l
            f+=r
        else:
            c+=l
            d+=r
        u,v=u*a//(P*(j+1)),-(-v*b//(P*(j+1)))
    z=((c-1,d+1),(e-1,f+1))
    for _ in range(4):
        z=prod(z,z)
    return z


def phases(theta):
    z=phase(theta)
    z2=prod(z,z)
    return [None,z,z2,prod(z,z2),prod(z2,z2)]


def floor_exp(x):
    a,b=exp(x)
    check(a//P==b//P,"exponential floor")
    return a//P


def source(L,meshes):
    """Build A,C, q, and direct b for all requested meshes at a single length."""
    w=scale(PI,2/L)
    pts=sorted({L*i/m for m in meshes for i in range(m+1)})
    snaps={}
    altered={'no2':{},'flip':{}}
    moment=[ZERO]*3
    waves=[(ZERO,ZERO)]*5
    slopes=[(ZERO,ZERO)]*5
    n=0
    for x in pts:
        end=floor_exp(x)
        while n<end:
            n+=1
            r=isqrt(P*P//n)
            r=(r,r+1)
            t=log(n)
            rt=mul(r,t)
            moment=[add(moment[0],r),add(moment[1],rt),add(moment[2],mul(rt,t))]
            p=phases(mul(w,t))
            for k in range(1,5):
                waves[k]=plus(waves[k],realmul(p[k],r))
                slopes[k]=plus(slopes[k],realmul(p[k],rt))
        # M_k(x) and oscillatory first moments at grid endpoints.
        g=times(inv(exp(x/2)),end)
        a,b,c=moment
        M=[sub(times(g,2),a),
           sub(scale(g,2*x+4),add(b,times(a,4))),
           sub(scale(g,2*x*x+8*x+16),add(c,add(times(b,8),times(a,16))))]
        px=phases(scale(w,x))
        N=[None]
        for k in range(1,5):
            d=cinv((box(Q(1,2)),times(w,-k)))
            d2=prod(d,d)
            edge=prod(realmul(px[k],g),plus(realmul(d,box(x)),d2))
            N.append(plus(edge,minus(slopes[k],plus(prod(slopes[k],d),prod(waves[k],d2)))))
        snaps[x]=(M,N,px)
        altered['flip'][x]=[sub(times(v,2),z) for v,z in zip(moment,M)]
        if end>=2:
            rt=inv(sqrt(2))
            lt=mul(rt,LOG2)
            v=inv(exp(x/2))
            event=[sub(times(v,2),rt),
                   sub(scale(v,2*x+4),add(lt,times(rt,4))),
                   sub(scale(v,2*x*x+8*x+16),add(mul(lt,LOG2),add(times(lt,8),times(rt,16))))]
            altered['no2'][x]=[sub(z,c) for z,c in zip(M,event)]
        else:
            altered['no2'][x]=M
    check(n==floor_exp(L))
    out={}
    for m in meshes:
        h=L/m
        g=inv(sqrt(h))
        def matrices(table):
            A=[ZERO]*m
            C=[ZERO]*m
            for i in range(m):
                # Jump at 0 is included in the first interval.
                left=table[h*i] if i else [ZERO]*3
                right=table[h*(i+1)]
                dif=[sub(t,s) for t,s in zip(right,left)]
                for k,z in enumerate([A,C]):
                    z[i]=add(z[i],sub(times(dif[k],i+1),scale(dif[k+1],1/h)))
                    if i+1<m:
                        z[i+1]=add(z[i+1],sub(scale(dif[k+1],1/h),times(dif[k],i)))
            return A,C
        A,C=matrices({x:s[0] for x,s in snaps.items()})
        if m==6:
            for variant,table in altered.items():
                out[variant]=matrices(table)
        probes=[]
        for j in range(5):
            # Primitive F(x)=dc*x+2 Re sum gamma_k exp(i*k*w*x).
            dc=box(Q(-comb(8,4),4*256) if j==0 else 0)
            gamma=[None]
            for k in range(1,5):
                t=times(w,k)
                coeff=scale(add(mul(t,t),box(Q(1,4))),Q(-(-1)**k*comb(8,4+k),256))
                z=(ZERO,times(mul(coeff,inv(t)),-1))
                for _ in range(j):
                    z=prod(z,(ZERO,t))
                gamma.append(z)
            F=[]
            J=[]
            for i in range(m+1):
                x=h*i
                M,N,_=snaps[L-x]
                fx=scale(dc,x)
                jx=mul(dc,add(scale(M[1],x),M[2]))
                for k in range(1,5):
                    a=prod(gamma[k],snaps[x][2][k])
                    fx=add(fx,times(a[0],2))
                    jx=add(jx,times(prod(a,N[k])[0],2))
                F.append(fx)
                J.append(jx)
            q=[mul(g,sub(F[i+1],F[i])) for i in range(m)]
            b=[]
            for i in range(m):
                tail=sub(snaps[L-h*i][0][1],snaps[L-h*(i+1)][0][1])
                b.append(mul(g,add(sub(J[i+1],J[i]),mul(tail,F[-1]))))
            probes.append((q,b))
        out[m]=(A,C,probes)
    return out


if __name__=="__main__":
    import json
    from pathlib import Path
    import sys
    for name,L,meshes in [('main',Q(49,4),[3,4,5,6,12,24,48]),('hold',Q(9),[4,6,12,24,48])]:
        data=source(L,meshes)
        (Path(sys.argv[1])/(name+'.json')).write_text(json.dumps(data))

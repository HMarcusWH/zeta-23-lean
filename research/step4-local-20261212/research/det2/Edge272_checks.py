"""Integer interval quadrature and rational guards for Edge272.md.
No external packages. Python 3.11+. The known estimates 3.14 < pi < 22/7,
2.718 < e < 2.72 and cited theorems are inputs. This is not a zeta-zero scan.
"""
from fractions import Fraction as R
from math import factorial
from collections import Counter

checks=Counter()
def guard(name, test):
    if not test: raise ArithmeticError(name)
    checks[name]+=1

def logbounds(x):
    def atanh2(y):
        t=(y-1)/(y+1)
        n=20
        a=2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
        return a,a+2*t**(2*n+1)/((2*n+1)*(1-t*t))
    x=R(x)
    guard("log input",x>=1)
    n=0
    while x>=2:
        x/=2
        n+=1
    a,b=atanh2(R(2))
    c,d=atanh2(x)
    return n*a+c,n*b+d
def lo(x): return logbounds(x)[0]
def hi(x): return logbounds(x)[1]

# A closed real interval uses signed integer endpoints divided by 2**96.
S=1<<96
def point(x):
    v=R(x)*S
    return (v.numerator//v.denominator,-((-v.numerator)//v.denominator))
def hull(a,b): return (point(a)[0],point(b)[1])
def add(a,b): return a[0]+b[0], a[1]+b[1]
def sub(a,b): return a[0]-b[1], a[1]-b[0]
def times(a,b):
    v=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(v)//S,-((-max(v))//S)
def scale(a,n): return (a[0]*n,a[1]*n) if n>=0 else (a[1]*n,a[0]*n)
def inv(a):
    if a[0]<=0: raise ArithmeticError("nonpositive denominator")
    return S*S//a[1],-((-S*S)//a[0])
def low(a): return R(a[0],S)
def high(a): return R(a[1],S)
def taylor(kind,x):
    guard("Taylor input",max(abs(low(x)),abs(high(x)))<=3)
    eps=R(21*3**61,factorial(61))
    result=hull(-eps,eps)
    for i in range(60,-1,-1):
        sign={"exp":1,"cos":[1,0,-1,0][i%4],"sin":[0,1,0,-1][i%4]}[kind]
        result=add(times(x,result),point(R(sign,factorial(i))))
    return result

theta=R('1.1338')
ct=taylor("cos",point(theta))
st=taylor("sin",point(theta))
ct2=taylor("cos",point(2*theta))
st2=taylor("sin",point(2*theta))
sec2=inv(times(ct,ct))
tan=times(st,inv(ct))
d=times(point(2*theta),inv(tan))
w0=times(sec2,sub(add(times(point(theta),tan),times(point(R(3,2)),d)),point(3)))
guard("support",1<low(d)<high(d)<R('1.06'))
guard("weight",0<low(w0)<high(w0)<6)
guard("autocorrelation",high(d)*high(sec2)**2*high(tan)**2 < 200)
guard("first derivative",6*200<35**2)
# BTY trigonometric polynomial from the exact integer square.
cc=(4,-8,2,20,-9,-34,27,91,-27,-201,32,895,1949,2389,1896,949,239)
aa=[R((1+(k>0))*sum(x*y for x,y in zip(cc,cc[k:])),sum(x*x for x in cc))
    for k in range(17)]
a=sum(aa[1:])
guard("polynomial",aa[0]==1 and min(aa)>0 and aa[1]==R(865534,497079)
      and a==R(2919857,828465) and a<4)
H=3*10**12
# psi(3/2)=2−gamma−2log2, gamma>=H_n−log(n+1).
eulerlo=sum(R(1,i) for i in range(1,4097))-hi(4097)
psi15=2-eulerlo-2*lo(2)
guard("digamma",psi15<R(".037"))
guard("digamma",R(22,7)/H+R(9,2*H*H)<R(1,10**10))
Gupper=(psi15-lo(R("3.14"))-a*lo(R("6.28"))
        +sum(aa[k]*hi(k) for k in range(1,17))+a/R(10**10))/4
guard("gamma coefficient",Gupper < -R('1.5'))
guard("initial strip",R('5.573412')*hi(289*H)*R('.005')<1)
guard("first displacement",16*18*H+H//4<=289*H)
guard("second displacement",16*R('1.1')*H+H//4<=18*H)
guard("tail",hi(289*H)<35)
guard("tail",10*(R(43,(H//4)**2)+R(44,H//4))<R(1,10**9))
guard("tail",R(5,10**9)+4*R(1,H**2)+4*R(1,H)+R("0.0074")**3*25<R(".0001"))
guard("digamma real correction", R(1,8)+R(1,16)<R(1,4))
U=R(".0074")
Dmax=R("1.06")
secondL1=U**2*200*Dmax+U**2*35+U*6/4
guard("IBP",R("0.00645")*Dmax/R(".0074")<1)
guard("IBP",R(".005")*Dmax/R(".0065")<1)
guard("IBP",6*U+6*U/4+3*secondL1<1)
guard("grid error",200*3+6*3*6400+6*76800
      +2*35*3*40+2*35*480+2*6*40*480<10**6)

N=65536
one,zero=point(1),point(0)
step=times(d,point(R(1,N)))
cosstep=taylor("cos",point(2*theta/N))
sinstep=taylor("sin",point(2*theta/N))
def kernel(i,c,s):
    # c=cos(2 theta i/N), s=sin(2 theta i/N).
    dc=scale(step,N-i)
    a=times(sec2,times(times(dc,point(R(1,2))),c))
    b=times(sub(times(st2,c),times(ct2,s)),inv(st2))
    cc=times(sub(times(st,c),times(ct,s)),inv(st))
    return times(sec2,sub(add(add(a,dc),b),scale(add(one,cc),2)))

grid=[]
c,s=one,zero
for i in range(N+1):
    wi=kernel(i,c,s)
    grid.append(scale(wi,1 if i in (0,N) else 2))
    c,s=sub(times(c,cosstep),times(s,sinstep)),add(times(s,cosstep),times(c,sinstep))
guard("endpoints",low(grid[0])<=high(w0) and high(grid[0])>=low(w0)
      and low(grid[-1])<=0<=high(grid[-1]))

def stage(label,B,eta,target,upper):
    sigma=1-B
    checks_z=[target-B,sigma-target,-B]
    guard("scaled arguments",max(abs(z)/eta for z in checks_z+[2*sigma-1])<160)
    factors=[taylor("exp",times(step,point(-z/eta))) for z in checks_z+[2*sigma-1]]
    vals=[one]*4
    sums=[zero]*3
    for weight in grid:
        f=times(weight,inv(add(one,vals[3])))
        for q in range(3): sums[q]=add(sums[q],times(f,vals[q]))
        vals=[times(v,m) for v,m in zip(vals,factors)]
    error=Dmax**3*10**6/(12*N*N)
    fs=[add(times(times(x,step),point(R(1,2))),hull(-error,error)) for x in sums]
    guard("integral precision",max(high(x)-low(x) for x in fs)<R(1,10000))
    lhs=aa[1]*(low(fs[0])+low(fs[1]))-high(fs[2])
    rhs=eta*high(w0)*(a*hi(upper)/4-R('1.5'))+R('0.0001')
    guard("strict contradiction",lhs>rhs+R("0.005"))
    # Outward rounding to 9 places. Print integer ratios, not float estimates.
    print(label)
    print("scaled by 10^9, F enclosures",
          [(x[0]*10**9//S,-((-x[1]*10**9)//S)) for x in fs])
    print("scaled by 10^9, zero lower, archimedean upper, excess lower",
          lhs*10**9//1,-((-rhs*10**9)//1),(lhs-rhs)*10**9//1)
stage("first",R(".005"),R(".0065"),R(".00645"),18*H)
stage("second",R(".00645"),R(".0074"),R(".00745"),R("1.1")*H)

B=R('2.313')
guard("sine envelope",2*R(22,7)/(R('2.718')*(1-R(13,H)))<B)
for T,disp in [(H,R('.49255')),(R('1.1')*H,R(1,2)-R(5,28)/hi(R('1.1')*H))]:
    guard("edge slope",disp-4*lo(272*T/B)/272 < -R(1,20000))
    guard("edge derivative",4-4*lo(T/(2*B)) < -100)
    guard("edge coefficient", hi(2*10**5)+4*hi(61*T*T)<261)
guard("edge norm", R(2*272,9)<61)
guard("edge tail", R(5,28)*272 < 2*lo(H)**2)
guard("short",4*10**7<(R(3,10)*272)**4)
guard("short",382+10*hi(16)<70*8 and 10<70*R(3,4)*8)
guard("long",382+10*hi(4*10**7)<R(4*10**7,40000))
guard("long",10<R(4*10**7,40000))
print("aperture",272**4,(272*273)**4)
for k in sorted(checks): print(k,checks[k])
print("PASS",sum(checks.values()),"guards with rational or outward dyadic arithmetic")

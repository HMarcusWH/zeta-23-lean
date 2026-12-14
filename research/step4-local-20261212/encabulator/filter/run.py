"""Exact interval controls and independent dual replay for the Fourier filter."""
from fractions import Fraction as Q, Fraction
from functools import lru_cache
from math import isqrt
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REPO = (Path(sys.argv[1]) if len(sys.argv)>1 else ROOT.parent/'repo').resolve()
OUT = Path(sys.argv[2]) if len(sys.argv)>2 else Path.cwd()/'encabulator-filter-replay'
OUT.mkdir(exist_ok=True, parents=True)
REV = "e4eb516643ceeae2cd2cce9cced053bfd22baafe"
if not __debug__:
    raise RuntimeError("Run controls without -O. The replay below also tests optimized Python.")


def run(args, reject=False):
    p = subprocess.run(args,cwd=REPO,capture_output=True)
    if reject:
        assert p.returncode != 0, (args,p.stdout[:240])
    else:
        assert p.returncode == 0, (args,p.stderr[:600])
    return p


def exp_pair(x):
    x=Q(x)
    assert 0<=x<=22
    term=Q(1)
    s=term
    for i in range(1,151):
        term *= x/i
        s += term
    return s,s+term*x/151/(1-x/152)


def up(x):
    return Q(-(-x*10**8//1),10**8)


def encode(x):
    return (json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()


def save(p,x):
    p.write_bytes(encode(x))
    return str(p.resolve())


def checked_max(table, pole):
    # All vertices of the upper envelope of the feasible hypograph.
    pts={Q(0), Q(1)}
    for a,b in table:
        for c,d in table:
            if b-a != d-c:
                x=(c-a)/(b-a-d+c)
                if 0<x<1:
                    pts.add(x)
    def val(row,x):
        return row[0]*(1-x)+row[1]*x
    def vertex(x):
        y=min(val(row,x) for row in table)
        return 2*y+val(pole,x),[1-x,x,y]+[val(row,x)-y for row in table]
    return max(vertex(x) for x in pts)


def replay(p,cost,expected):
    model=expected['problem']
    source=save(p/'lp.input.json',model)
    goal=save(p/'lp.goal.json',expected)
    wrong=save(p/'lp.changed.json',{**expected,'value':str(-cost-Q(1,10**9))})
    js=['node','companions/proof-runtime/cli.mjs']
    data=run(js+['plan','linear-program',source]).stdout
    witness=json.loads(data)
    proof=str((p/'lp.proof.json').resolve())
    Path(proof).write_bytes(data)
    assert witness['statement']==expected
    result=json.loads(run(js+['admit',proof,goal]).stdout)
    assert result['status']=='established' and result['statement']==expected
    save(p/'admission.json',result)
    rej=run(js+['admit',proof,wrong],True)
    assert b'reject' in (rej.stdout+rej.stderr).lower() or b'differ' in (rej.stdout+rej.stderr).lower()
    for flag in (['-B'],['-B','-O']):
        py=[sys.executable,*flag,'verification/check_proof_v1.py',proof]
        assert run(py+[goal]).stdout==encode(expected)
        assert b'independently supplied goal differs' in run(py+[wrong],True).stderr


def case(name,B,M,U,logB,logM,arch,omega):
    p=OUT/name
    p.mkdir(exist_ok=True)
    A=10**12
    logB,logM,arch=map(Q,(logB,logM,arch))
    assert exp_pair(logB)[1]<B and exp_pair(logM)[0]>M
    assert 2*Q(22,7)*((M-1)//2)/4 < omega
    v=Q(B*M,A)
    assert v<=Q(1,20)
    assert 2*v*(2+logM)/(1-v)<Q('.65')
    assert exp_pair('.65')[1]<Q('1.92')
    assert 4*M*Q(omega,A)**2 < Q('0.000003')
    assert exp_pair('0.000003')[1]<1+Q('0.000004')
    assert Q(26,100)**33*4<Q('0.00001')
    assert Q('1.92')*(1+Q('0.00001'))/(1-Q('0.00001'))<2
    short=63000000 if U==16 else 2100
    assert 2*Q(22,7)*((M-1)//2)*20<short
    assert 4*M*Q(short,A)**2<Q('.016')
    assert exp_pair('.016')[1]<Q('1.017') and Q('1.92')*1017/983<2
    assert B>=20000 and exp_pair(2)[1]<8
    t=Q(2*B-1,2)
    assert 8*(8/t+1/t**2)<Q('.004') and 44/t<Q('.003')
    assert exp_pair('4.1')[1]<20*Q('3.14')
    assert Q('4.1')-Q('2.8')-1-Q(1,20)-exp_pair(Q(1,40))[1]/10>0
    assert logB-Q('2.8')-8/Q('3.14')-Q(8,B)-Q('0.000001')>arch
    assert Q(2*22,7)*24*(Q(3,2)+exp_pair(Q(U,2))[1]/2)*A*A/(B*3**66)<Q('0.00001')
    end=[]
    for L in (4,U):
        lo,hi=exp_pair(Q(L,2))
        t=Q(2*B-1,2)
        b=L/lo
        u=hi*(2*L/t+1/t**2)
        price=[up((r+s)*b+r*u/q) for q,r,s in [(1,1,0),(2,1,1),(6,2,2),(30,8,3)]]
        end.append((price,up((12+4*hi)/t)))
    pole=[x[1] for x in end]
    table=list(zip(*(x[0] for x in end)))
    z=Q(0)
    objective=[-pole[0],-pole[1],Q(-2)]+[z]*4
    rows=[[Q(1),Q(1)]+[z]*5]
    for i,(l,r) in enumerate(table):
        rows.append([-l,-r,Q(1)]+[Q(i==j) for j in range(4)])
    model=dict(objective=list(map(str,objective)),constraints=[list(map(str,row)) for row in rows],rhs=['1','0','0','0','0'])
    cost,point=checked_max(table,pole)
    assert sum(a*b for a,b in zip(objective,point))==-cost and min(point)>=0
    assert arch-cost-Q('0.0001')>Q('0.5038' if U==16 else '0.6758')
    expected=dict(type='linearProgramOptimal',problem=model,point=list(map(str,point)),value=str(-cost))
    replay(p,cost,expected)
    report=dict(name=name,maxLength=U,maxModes=M,B=B,
        archLower=str(arch),lpCostUpper=str(cost),scaledSurplusLower=str(arch-cost-Q(1,10000)),
        modes=['Node','Python','optimized Python'],rejections=3,
        scope="Rational budgets only. The analytic input inequalities are proved on paper.")
    save(p/'summary.json',report)
    print(name, 'LP cost',cost,'surplus exceeds',float(arch-cost-Q('0.0001')),'replays 3, negative controls 3')


assert run(['git','rev-parse','HEAD']).stdout.decode().strip()==REV
case('wide',20000,1000001,16,'9.903','13.82','4.54',800000)
case('long',1500000000,33,40,'21.12','3.5','15.77',26)



CELLS = 2048
SCALE = 10**14
LIMIT = 512
TERMS = 32
ROUNDS = 24


def ceil_ratio(x, y):
    return -(-x // y)


def log_pair(r):
    # log((1+r)/(1-r)), by summing a positive power series.
    if not 0 <= r <= Fraction(1,3):
        raise ArithmeticError("range reduction")
    power = r
    total = Fraction()
    for j in range(TERMS):
        total += 2*power/(2*j+1)
        power *= r*r
    return total, total + 2*power/((2*TERMS+1)*(1-r*r))


LOG2 = log_pair(Fraction(1,3))


@lru_cache(maxsize=None)
def log_bounds(n):
    k = n.bit_length()-1
    a,b = log_pair(Fraction(n-(1<<k), n+(1<<k)))
    return a + k*LOG2[0], b + k*LOG2[1]


def prime_powers():
    for prime in range(2, LIMIT+1):
        if any(prime % v == 0 for v in range(2,isqrt(prime)+1)):
            continue
        n = prime
        while n <= LIMIT:
            yield prime,n
            n *= prime


def shifts(length):
    length = Fraction(length)
    if not 0 < length < log_bounds(LIMIT+1)[0]:
        raise ArithmeticError("prime table is too short")
    for p,n in prime_powers():
        lo,hi = log_bounds(n)
        if lo >= length:
            continue
        k = (CELLS*lo)//length
        if not (k >= 0 and k < CELLS and CELLS*hi < (k+1)*length):
            raise ArithmeticError("rounding interval crosses a grid boundary")
        upper = log_bounds(p)[1]
        weight = ceil_ratio(SCALE**2 * upper.numerator,
                            upper.denominator * isqrt(n*SCALE**2))
        yield k, weight


def schur(length):
    cells = CELLS
    shift_list = list(shifts(length))
    v = [SCALE]*cells
    for step in range(ROUNDS+1):
        # For a shift by k plus a fraction of a cell the two possible
        # destination indices are i+k and i+k+1, or i-k and i-k-1.
        hi = [max(x,y) for x,y in zip(v,v[1:]+[0])]
        lo = [max(x,y) for x,y in zip(v,[0]+v[:-1])]
        total = [0]*cells
        for k,w in shift_list:
            for i in range(cells-k):
                total[i] += w*hi[i+k]
                total[i+k] += w*lo[i]
        if step < ROUNDS:
            v = [x+y//(20*SCALE) for x,y in zip(v,total)]
    # Only the final row inequalities certify the bound.
    cap = max(ceil_ratio(10**6*y,SCALE*x) for x,y in zip(v,total))
    if not all(x>0 and 10**6*y <= cap*SCALE*x for x,y in zip(v,total)):
        raise ArithmeticError("Schur bound failed")
    return cap,[Q(y,SCALE*x) for x,y in zip(v,total)],v


def verify_block(args):
    offset, ratios = args
    p=OUT/'schur'/f'{offset:04d}'
    p.mkdir(parents=True,exist_ok=True)
    model=dict(objective=[str(-r) for r in ratios],constraints=[['1']*len(ratios)],rhs=['1'])
    point=['0']*len(ratios)
    cost=max(ratios)
    point[ratios.index(cost)]='1'
    expected=dict(type='linearProgramOptimal',problem=model,point=point,value=str(-cost))
    replay(p,cost,expected)
    return cost


def full_interval():
    from concurrent.futures import ThreadPoolExecutor
    p=50000000000
    delta=Q('1.6')/(3*10**12)
    degree=2*(p-9999)
    assert Q('5.87')+4*p*delta<Q('5.98')
    assert Q(2_990,1000)*33200000000<degree*Q('.993')
    low,high=exp_pair('.1')
    assert Q('.993')*(high-1/high)/2-Q('.1') < -Q('.0005')
    assert exp_pair('11.1905')[1]**2*2*Q(22,7)<33200000000
    assert (Q(22,7)/Q('3.2'))**20000<1/Q(10**100)
    assert 8*Q(22,7)/delta < exp_pair(16)[0]**2
    assert 4*p*delta< Q('.11')
    cap,ratios,v=schur("5.98")
    assert len(ratios)==CELLS and cap==22351106
    blocks=[(i,ratios[i:i+24]) for i in range(0,CELLS,24)]
    with ThreadPoolExecutor(max_workers=3) as pool:
        scores=list(pool.map(verify_block,blocks))
    assert max(scores)==max(ratios) and max(scores)<=Q(cap,10**6)
    save(OUT/'schur'/'summary.json',dict(interval="5.98",cells=CELLS,rounds=ROUNDS,
        scale=SCALE,weights=list(map(str,v)),upper=str(max(scores)),blocks=len(scores),
        goalsPassed=3*len(scores),changedGoalsRejected=3*len(scores)))
    print('Schur row LPs',len(blocks),'max',max(scores),'<=',Q(cap,10**6),
          'replays',3*len(scores),'negative controls',3*len(scores))


full_interval()

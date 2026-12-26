"""Replay finite checks supporting S5-Transfer. No external theorem is certified here."""
import sys, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import core
from collections import defaultdict
from arithmetic import elementary, require, isqrt, Q, fac
from moments import ROOT, allmom
from strategy import engine, check
import low,copy
MAKE='--construct' in sys.argv
DATA=ROOT/'evidence'
def read(key):return json.loads((DATA/(key+'.json')).read_text())
def record(key,row):
    if MAKE:
        with (DATA/(key+'.json')).open('x') as out:out.write(core.wire(row))
    require(row==read(key),key)
    return core.H(row)

def graph():
    cat=json.loads(core.cg.PRODUCT.read_text())
    ids="""AREA_SIGNS AREA_ROWS AREA_LOCALIZATION A_SIGNED_OBSERVATION B_CAUSAL
    ACTUAL_UPPER ACTUAL_FIELD_TRANSFER COMPLETE_WEIGHTED_UPPER HIST-S-TRACE HIST-S-POLE
    HIST-S-CUTOFF N20_COARSE_GRID_CONTROL N20_PUNCTURED_PATH_CONTROL N20_TOTAL_CUT_DETECTOR
    N20_JOINT_ARITHMETIC_UPPER N20_NEUTRAL_BAND N20_LOCAL_PRIME_GRAPH_CUT N20_SHARED_ANCESTOR
    C1_COFINAL_MOMENT_SLICES PRIME_VARIANCE PARITY_BARRIER PRIME_GRID PRIMEAREAINTEGRAL
    WHOLE_SHELLS SIGNED_PACKET SELECTED_SUPPORT SURVEY-STATIONARY_ORIGIN
    SURVEY-EULER_VARIATION SURVEY-HYPERBOLA_ALIAS SURVEY-SQUARE_MAIN SURVEY-BANDWIDTH_MOMENTS
    SURVEY-HANKEL_DIRECTION NORM_LOSS RETAINED_TRIAL_BOUND PAPER_ROUTE_VALIDATION STEP4 RH""".split()
    return dict(catalog=cat['catalog_sha256'],nodes=len(cat['nodes']),queries={i:core.cg.explain(cat,i) for i in ids})

def solve_primitive():
    # In the divided-power basis, (D-k)P=w^r/r! on the k-th exponential.
    out={}
    for k in range(1,13):
        r=15
        matrix=[[str((j==i+1)-k*(j==i)) for j in range(r+1)] for i in range(r+1)]
        goal=dict(kind='linear_solve',dimension=r+1,matrix=matrix,rhs=['0']*r+['1'])
        if MAKE:
            v=engine.solve(goal,'structured',1000000,4096)
            require(v['status']=='verified','solve')
            e=v['evidence']
        else:e=read('primitive')[str(k)]['evidence']
        z=check.admit(goal,e)['result']
        require(z['kind']=='unique' and z['structured']['family']=='toeplitz','structured')
        require(list(map(Q,z['solution']))==[Q(-1,k**(1+r-i)) for i in range(r+1)],'antiderivative')
        bad=copy.deepcopy(goal)
        bad['matrix'][1][1]=str(1-k)
        core.reject(lambda:check.admit(bad,e))
        out[str(k)]=dict(problem=goal,evidence=e,answer=z['solution'])
    return out

def native():
    # Normalized by sqrt(Y). Treat coefficients of log p formally.
    mu,pr=elementary(256)
    def valuations(n):
        while n>1:
            for p in pr:
                if n%p==0:
                    n//=p
                    yield p
                    break
    out=[]
    for A in range(2,70):
        M=isqrt(isqrt(A**3))
        require(M**4<=A**3<(M+1)**4,'cutoff')
        Y=3*A+1
        U,V,C=defaultdict(Q),defaultdict(Q),defaultdict(Q)
        for n in range(A+1,Y+1):
            f=Q(Y-n,n*Y)
            for m in range(1,n+1):
                if n%m:continue
                for p in valuations(n//m):(U if m>M else V)[p]+=mu[m]*f
            pp=set(valuations(n))
            if len(pp)==1:C[pp.pop()]+=f
        for p in pr:require(U[p]+V[p]==C[p],'Möbius convolution')
        out.append(dict(A=A,M=M,Y=Y,coeff=core.H([[p,str(U[p]),str(V[p]),str(C[p])] for p in pr])))
    return out

def plans(z,cases):
    P={}
    def cert(key,u,v=0):
        u,v=Q(u),Q(v)
        require(u>v>=0,key)
        g=1<<56; lo=Q(1); hi=Q(-((-v*g)//u),g)
        require(lo>hi,"outward rounding")
        P[key]=core.plan([lo,-hi],0,1,True)
    cert('center',Q(6,10000),Q(sum(map(abs,z['center'][:2])),z['scale']))
    cert('slope',Q(z['center'][2],z['scale']),Q(18,10))
    cert('minimum',Q(z['min_gap'],z['scale']),1)
    cert('disk',Q(18,10)*Q(2,1000),Q(601,10**6)+300*Q(2,1000)**2)
    cert('grid',Q(1,2000),300*Q(1,2000)**2+Q(1,10**9))
    def exp_pair(x):
        q=sum(x**k/fac(k) for k in range(100))
        return q,q+2*x**100/fac(100)
    cert('eta',2**128*Q(99,100)*Q(1,10**10),exp_pair(Q(22,7)*Q(20002,1000)/4)[1]**4)
    cert('first',12500,exp_pair(Q(225,24))[1])
    cert('ratio',exp_pair(Q(41,24))[0],4*Q(22,20))
    cert('tail',Q(12,10**6)*exp_pair(Q(400,24))[0],Q(4,3)*2*20*Q(5,2)*Q(21,14))
    cert('chebyshev-base',8,Q(14,5)**2)
    cert('chebyshev-rate',Q(29,5)**2,32)
    cert('jensen',Q(19,10)**2,Q(5,2)*exp_pair(Q(1,3))[1])
    cert('jensen-count',exp_pair(Q(20,3))[0],550)
    cert('theta-positive',2*(Q(8,10**5)-Q(12,10**6)),Q(1,10**4))
    # Parameter checks on d in [0,1/1000], xi=d/1000, a=1/2-d.
    # (1-a*(2+60*xi))/d=1.97+.06*d; 
    # (.5+a*(-1+xi))/d=1+a/1000; X^-1/2+8d has a larger exponent.
    P['tensor-expense']=core.plan([Q(197,100),Q(6,100)],0,Q(1,1000),True)
    P['prime-slack']=core.plan([Q(13999,2000),Q(1,1000)],0,Q(1,1000),True)
    cert('mesh',3,Q(1000,499)+Q(2,10**6))
    for t in cases:
        for j,(l,r) in enumerate(t['normalized']):
            g=1<<44; a,b=Q(l*g//t['den'],g),Q(-(-r*g//t['den']),g)
            P[f"{t['N']}-{j}"]=core.plan([1-a*a,-2*a*(b-a),-(b-a)**2],0,1,True)
    certs=({k:core.pg.construct(v)[0] for k,v in P.items()} if MAKE else read('proofs'))
    require(set(certs)==set(P),'inventory')
    for k,g in P.items():
        v=core.pg.verify(g,certs[k])
        require(v['status']=='established' and not v['unresolved'],'proof')
        bad=copy.deepcopy(g)
        bad['nodes'][0]['goal']['coefficients'][0][0][0]='-1'
        core.reject(lambda:core.pg.verify(bad,certs[k]))
    return P,certs


def dependencies():
    route={
        'ACH.A1':[], 'T4.2':['ACH.A1'], 'L4.3':['T4.2'],
        'T5.5':['T4.2','L4.3'], 'T5.6':['T4.2','L4.3'],
        'same_family':['T5.5','T5.6'],
        'local_complex_analysis':[], 'moment_weights':[],
        'compact_spline':['local_complex_analysis','moment_weights'],
        'simultaneous_lifts':['compact_spline'],
        'line_consequence':['simultaneous_lifts','same_family'],
        'short_polynomial':['moment_weights','local_complex_analysis'],
        'equation10':['short_polynomial','line_consequence'],
        'low_root':['local_complex_analysis'], 'two_endpoints':['equation10','low_root'],
        'mertens':['line_consequence'], 'ramp':['line_consequence'],
        'sampling':[], 'S5Abs1':['ramp','sampling'],
        'S5_rate':['S5Abs1','low_root','mertens']}
    def validate(g):
        core.ool.validate_route([dict(id=i,inputs=a) for i,a in g.items()],frozenset(route))
        def anc(z):
            return {z}.union(*(anc(x) for x in g[z]))
        for target in ['equation10','S5Abs1']:
            require({'T5.5','T5.6','ACH.A1','simultaneous_lifts'}<=anc(target),'missing transfer')
    validate(route)
    core.reject(lambda:validate(dict(route,same_family=['T5.5'])))
    core.reject(lambda:validate(dict(route,compact_spline=['equation10'])))
    banned=['inherit_Zeta23Arithmetic','assume_RH','assume_equation10','assume_S5Abs','choose_new_L_per_dilation','different_tensor_family']
    allow=[core.H(x) for x in route]
    for x in banned:core.reject(lambda:core.ool.check_context(allow,allow+[core.H(x)],[core.H(x)]))
    return dict(graph=route,excluded=banned,
        scope="Paper implications with external theorem inputs. The finite replay does not verify theorems or Lean.",
        external=["ACH.A1","T4.2","L4.3","T5.5","T5.6"],sources=[core.ZETA,core.ENC,'0a7d702ba75db81ba09de7600adeefcd637588c1'])

def main():
    if MAKE:DATA.mkdir(exist_ok=False)
    dig={}
    def add(k,v):dig[k]=record(k,v)
    nav=graph();add('opica',nav)
    print(len(nav['queries']),'OPICA queries over',nav['nodes'],'nodes',flush=True)
    s=solve_primitive();add('primitive',s)
    u=native();add('native',u)
    print(len(s),'Toeplitz solves and',len(u),'native identities',flush=True)
    z=low.validate(low.metrics());add('low',z)
    core.reject(lambda:low.validate(dict(z,min_gap=0)))
    print('Low-zero grid and disk checked',flush=True)
    cases=[]
    for n in (4,6,8,10):
        row=allmom(n)
        cases.append(row)
        print(n,row['active'],[round(l/row['den'],10) for l,u in row['normalized']],flush=True)
    add('moments',cases)
    P,E=plans(z,cases)
    add('plans',P);add('proofs',E)
    route=dependencies()
    add('route',route)
    gates=[dict(id=k,identity={'source':core.H(route['sources'])},scope='CURRENT_HOST',checker=k+'-recompute') for k in dig]
    stored=dig if MAKE else read('gates')
    require(dig==stored,'bindings')
    seen=[dict(g,status='PASS',evidence=[stored[g['id']]]) for g in gates]
    def match(a,b):return b['evidence']==[dig[a['id']]]
    core.ff.verify_required_gates(gates,seen,match)
    core.reject(lambda:core.ff.verify_required_gates(gates,seen[:-1],match))
    record('gates',dig)
    print(len(P),'inequality certificates,',len(P)+len(s)+10,'negative controls')
    print('PASS for finite evidence. For Lean theorem checks run build.py full.')
if __name__=='__main__': main()


"""M26 exact finite controls. Not an analytic theorem or Lean receipt."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm
import json

counts = Counter()
def check(name, condition):
    if not condition:
        raise ValueError(f'FAILED: {name}')
    counts[name] += 1

def powr(base, exp):
    """x=base^denominator is passed as (base, denominator). Exact integer exponent."""
    b, denominator = base
    e = F(exp)*denominator
    if e.denominator != 1:
        raise ValueError('nonintegral fixture exponent')
    return F(b)**int(e)

# Rebase window monotonicity on exact log-scale fixtures.  The sixth-power
# check is equivalent to the corresponding logarithmic inequality for u>0.
# These are reduced scale implications, not full admissible adelic Data.
for X, scale, slack in product([F(1,2),F(2),F(33),F(10**4)], [1,2,7], [0,1,3]):
    t=10**6*X
    if t<1: raise ValueError('window')
    U=t*t+slack*t
    ell=scale*max(10**6*U,U**6)
    fixed=(X,ell,23,17,9201) # symbolic fixed first-scale metadata
    for j in range(33):
        u=t+(t*t-t)*F(j,32)
        check('window_endpoints',t<=u<=t*t)
        check('initial_upper',u<=U)
        check('upper_scale_monotone',10**6*u<=ell)
        check('sixth_power_log_constraint',u**6<=ell)
        rebased=(*fixed,u)
        check('unchanged_first_scale_fields',rebased[:-1]==fixed)
# First two Data.scale constraints only involve first-scale logarithms.
# The exact coefficient upper follows from log ell <= X/100 <= 10^6 X.
for logell in [F(-5),F(0),F(1),F(10**12),F(64*10**12),F(10**15)]:
    for X in [max(F(1),100*logell),max(F(1),100*logell)+1, max(F(1),100*logell)*2]:
        check('coefficient_log_cap',100*logell<=X and logell<=10**6*X)

# Same-prime exact source remainder and cancellation of A_long.
# Use x=base^den and eps=e/den so all needed powers are rational exactly.
for base,den,e in product([2,3,7], [200,240,512], [1,2]):
    eps=F(e,den)
    if not 0<eps<F(1,100): continue
    xpow=(base,den); ell=powr(xpow,eps); root=powr(xpow,F(1,2));
    cap=powr(xpow,-F(1,2)+5*eps)
    for phi,tops,extra,mul,A_long,rm1,r1,res_factor in product(
        [1,3840], [1,7,23], [0,1], [1,2], [1,17], [F(-3),F(0),F(5)], [F(-2),F(0),F(4)], [F(-1),F(0),F(1,2),F(1)]):
        thick=(tops+int(ell)-1)//int(ell)+extra
        A=F(tops,thick); m=mul*root; f=phi*tops
        L=f*A_long*ell**4; Rcap=12*L/m/A_long/thick
        res=res_factor*Rcap
        rm=rm1-A*r1+res
        rem=A_long*(thick*(rm-rm1)+tops*r1)
        check('thick_ratio_paid',0<A<=ell)
        check('same_signed_remainder_identity',res==rem/A_long/thick)
        check('same_family_twelve_budget',m*rem<=12*L)
        check('long_order_exact_cancellation',Rcap==12*phi*A*ell**4/m)
        check('fifth_power_source_rate',Rcap<=12*phi*cap)
        check('normalized_signed_residual',rm-rm1+A*r1<=12*phi*cap)
        # Test signed-selector composition separately, without treating its
        # existence as a consequence of the residual inequality.
        selector_value=rm1-A*r1
        for signed_tail in [F(0),F(1,7),F(3)]:
            if selector_value<=signed_tail:
                check('signed_selector_composition',rm<=12*phi*cap+signed_tail)

# All requested tolerances, fixed epsilon and sigma=0; compare exponents
# exactly, and use a large enough base for absorption of fixed constants.
for eta in [F(1,k) for k in range(1,129)]+[F(2,7),F(5,3),F(1,10**6)]:
    eps=min(eta/12,F(1,200)); sig=F(0)
    check('relaxed_power_strict_slack',0<eps<F(1,100) and sig>=0 and 6*eps+sig<eta)
    check('stronger_rate_slack',5*eps<eta)
    p=-F(1,2)+5*eps
    check('tail_exponent_paid',F(-10**6)<=p)
    # x is represented symbolically by a base and a positive rational exponent;
    # choose x=(C+2)^(1/gap), so x^gap=C+2 exactly. No huge power evaluated.
    gap=eta-5*eps
    check('strict_absorption_exponent_identity',gap*(1/gap)==1)
# Explicit rational power fixtures for bounded common denominators.
for eta,eps in [(F(1,10),F(1,200)),(F(1,4),F(1,200)),(F(1,50),F(1,1000))]:
    p=-F(1,2)+5*eps; q=-F(1,2)+eta
    den=lcm(p.denominator,q.denominator)
    for C in [1,12,46080,1000000]:
        xpow=(C+2,den)
        check('fixed_constant_absorption', (C+1)*powr(xpow,p)<powr(xpow,q))

# Real allowed class. The finite reindexing test is not a divergence test.
M=18480; residue=9239
check('residue_unit',gcd(M,residue)==1)
check('totient_exact',sum(gcd(i,M)==1 for i in range(1,M+1))==3840)
check('constant_twelve_phi',12*3840==46080)
limit=600000
prime=bytearray(b'\x01')*(limit+1); prime[0:2]=b'\x00\x00'
for p in range(2,isqrt(limit)+1):
    if prime[p]: prime[p*p::p]=b'\x00'*(((limit-p*p)//p)+1)
# Formal log p coefficient 1/p, avoiding floating logs. The standard
# nonsummability theorem is not tested by this enumeration.
# Independently construct natural-number AP mass using trial division on
# the arithmetic progression, and subtype mass using the sieve.
def trial_prime(n):
    if n<2: return False
    return all(n%d for d in range(2,isqrt(n)+1))
allowed=[p for p in range(2,limit+1) if prime[p] and p%M==residue]
natural=[]
for n in range(residue,limit+1,M):
    check('class_implies_mod8_coprime',n%8==7 and gcd(n,M)==1)
    pp=trial_prime(n)
    check('mass_indicator_on_actual_class',pp==bool(prime[n]))
    if pp: natural.append((n,F(1,n)))
    else: check('nonprime_excluded',not prime[n])
check('same_actual_prime_population',[n for n,w in natural if w]!=[] and [n for n,w in natural if w]==allowed)
for cut in range(0,limit+1,1741):
    left=[(p,F(1,p)) for p in allowed if p<=cut]
    right=[(p,w) for p,w in natural if p<=cut]
    check('natural_subtype_finite_mass',left==right)
    # Synthetic supersets test the monotone count operation, not CountRich.
    sup=set(p for p in allowed if p<=cut)|{p for p in range(6,cut+1,5) if prime[p]}
    check('population_count_monotone',len(left)<=len(sup))

# Cofinal-to-complete window and exponent conversion; exact rational powers.
for k in range(1,65):
    kap=F(1,k); s=kap/4; den=lcm((3*s).denominator,(2*s).denominator,kap.denominator)
    for B,B0,base,C in product([0,2,17],[0,2,19],[2,3,5],[F(1),F(2),F(3,2)]):
        Y=base**den
        if Y<max(B,2,B0): continue
        y=(base,den)
        lo=powr(y,2*s); hi=powr(y,3*s); kp=powr(y,kap)
        E=C*C*(hi-lo)/(2*s)
        check('complete_window_threshold',Y>=max(B,2,B0))
        check('window_integral_nonnegative',0<=E)
        check('window_upper_drops_lower_endpoint',E<=C*C*hi/(2*s))
        check('good_exponent_conversion',C*C*hi/(2*s)<=C*C*kp/(2*s))
        check('cofinal_energy_constant_positive',C*C/(2*s)>0)
        check('fixed_tolerance_choice',0<s and 3*s<kap)
# Adversarial quantifier controls: per-u coefficients do not give one A.
# r0=2, (R_M(u), R_1(u))=(1,-1),(2,1); target residual <=0.
def residual(A,i):
    rm,r1=((F(1),F(-1)),(F(2),F(1)))[i]
    return 2-rm+A*r1
check('per_u_separate_witness',[residual(1,0),residual(0,1)]==[0,0])
check('no_common_A_by_sum',all(residual(F(a,16),0)+residual(F(a,16),1)==1 for a in range(65)))
# A one-sided negative value has zero positive-part energy, not its square.
for r in [F(-100),F(-1),F(0),F(2),F(7)]:
    upper=F(7)
    check('positive_part_square_bound',max(r,0)**2<=upper**2)
check('signed_square_falsifier',F(-100)**2>F(7)**2 and max(F(-100),0)**2==0)
# A single favorable x cannot supply a whole-window energy estimate.
# Unit weights are a finite illustrative density fixture.
check('single_point_not_complete_window',max(F(0),0)**2==0 and sum(max(v,0)**2 for v in [0,100,100])>100)
# Fixed-prime selection: exclusion and good property tested on same label.
for bits in range(1,1<<6):
    good={i for i in range(6) if bits>>i&1}
    for badbits in range(1<<6):
        bad={i for i in range(6) if badbits>>i&1}
        if good<=bad: continue
        d=min(good-bad)
        check('fixed_label_selection',d in good and d not in bad)
# A specific positive null sequence (finite checks do not prove convergence).
for i in range(1024):
    check('positive_null_sequence',F(1,i+1)>0 and F(1,i+2)<F(1,i+1))

print(json.dumps({'classification':'synthetic_exact_rational_controls_not_proof',
                  'checks':sum(counts.values()),'counts':dict(sorted(counts.items())),
                  'proof_authority':False,'status':'PASS'},sort_keys=True,indent=2))

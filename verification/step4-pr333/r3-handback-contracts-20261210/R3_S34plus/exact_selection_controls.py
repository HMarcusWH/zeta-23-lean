#!/usr/bin/env python3
"""Finite exact controls for the R3 selected-family cost/rank reductions.

Gaussian elimination and a separately implemented nonzero-minor oracle agree
on the integer row pools. Exhaustive independent subsets independently check
greedy cardinality-n cost and the rank-profile formulas. No floating point,
Lean qualification, actual arithmetic supplier, or general theorem acceptance
is claimed. All checks use explicit exceptions, including under python -O.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json
import math
import sys

CHECKS=Counter()
CASES=Counter()

def require(condition, label):
    if not condition:
        raise RuntimeError('FAILED finite control: '+label)
    CHECKS[label]+=1

@lru_cache(maxsize=None)
def rank_gauss(rows):
    if not rows:
        return 0
    a=[list(map(Fraction,row)) for row in rows]
    r=0
    for c in range(len(a[0])):
        pivot=next((k for k in range(r,len(a)) if a[k][c]),None)
        if pivot is None:
            continue
        a[r],a[pivot]=a[pivot],a[r]
        lead=a[r][c]
        a[r]=[v/lead for v in a[r]]
        for k in range(len(a)):
            if k!=r and a[k][c]:
                lead=a[k][c]
                a[k]=[v-lead*w for v,w in zip(a[k],a[r])]
        r+=1
        if r==len(a):
            break
    return r

def det_permutations(a):
    n=len(a)
    answer=0
    for perm in permutations(range(n)):
        inversions=sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        answer+=(-1 if inversions%2 else 1)*math.prod(a[i][perm[i]] for i in range(n))
    return answer

@lru_cache(maxsize=None)
def rank_minors(rows):
    if not rows:
        return 0
    for r in range(min(len(rows),len(rows[0])),0,-1):
        for rs in combinations(range(len(rows)),r):
            for cs in combinations(range(len(rows[0])),r):
                if det_permutations(tuple(tuple(rows[i][j] for j in cs) for i in rs)):
                    return r
    return 0

def subsets(m,n=None):
    if n is not None:
        yield from combinations(range(m),n)
    else:
        for k in range(m+1):
            yield from combinations(range(m),k)

def selected(rows,ids):
    return tuple(rows[i] for i in ids)

def greedy(rows,order,n):
    chosen=[]
    for i in order:
        if len(chosen)==n:
            break
        if rank_gauss(selected(rows,(*chosen,i)))>len(chosen):
            chosen.append(i)
    return tuple(chosen)

def independent_oracle(rows,n):
    return [s for s in subsets(len(rows),n) if rank_minors(selected(rows,s))==n]

def weight_cases(m,logarithmic=False):
    cases=set()
    if logarithmic:
        # Exact products 2^e2 3^e3 encode exp(sum of p-log prices).
        cases.update(product((2,3),repeat=m))
        for j in range(9):
            cases.add(tuple(2**((i+j)%3)*3**((2*i+j)//3%3) for i in range(m)))
        cases.add((1,)*m)
        cases.add((6,)*m)
    else:
        cases.update(product((0,1,2),repeat=m) if m<=4 else product((0,2),repeat=m))
        cases.add(tuple(i%3 for i in range(m)))
        cases.add(tuple(2-i%3 for i in range(m)))
        cases.add((-2,)*m)
        cases.add(tuple((-2,0,3)[i%3] for i in range(m)))
    return sorted(cases)

def weighted_controls(rows,logarithmic=False):
    m=len(rows)
    r=rank_minors(rows)
    oracles={n:independent_oracle(rows,n) for n in range(r+1)}
    kind='log_products' if logarithmic else 'integer_weights'
    for costs in weight_cases(m,logarithmic):
        levels=sorted(set(costs))
        for n in range(r+1):
            CASES[kind]+=1
            chosen=greedy(rows,sorted(range(m),key=lambda i:(costs[i],i)),n)
            require(len(chosen)==n,kind+'_target_cardinality')
            require(rank_minors(selected(rows,chosen))==n,kind+'_independent_by_minor_oracle')
            cost=lambda s: math.prod(costs[i] for i in s) if logarithmic else sum(costs[i] for i in s)
            oracle=min(cost(s) for s in oracles[n])
            require(cost(chosen)==oracle,kind+'_greedy_equals_exhaustive_minimum')
            previous=0
            profile=1 if logarithmic else 0
            ranks=[]
            for level in levels:
                ids=tuple(i for i,c in enumerate(costs) if c<=level)
                target=min(n,rank_minors(selected(rows,ids)))
                delta=target-previous
                require(sum(costs[i]<=level for i in chosen)==target,kind+'_every_prefix_rank_saturated')
                profile=profile*level**delta if logarithmic else profile+level*delta
                previous=target
                ranks.append(target)
            require(profile==oracle,kind+'_rank_increment_formula')
            if levels:
                if logarithmic:
                    tail=Fraction(levels[0]**n)
                    for j in range(len(levels)-1):
                        tail*=Fraction(levels[j+1],levels[j])**(n-ranks[j])
                else:
                    tail=n*levels[0]+sum((levels[j+1]-levels[j])*(n-ranks[j]) for j in range(len(levels)-1))
                require(tail==oracle,kind+'_tail_rank_formula')
        # No independent target beyond rank, even when many cheap rows exist.
        require(independent_oracle(rows,r+1)==[],kind+'_infeasible_rank_detected')

def two_tier_controls(rows):
    m=len(rows)
    r=rank_minors(rows)
    for low in subsets(m):
        lowset=set(low)
        rlow=rank_minors(selected(rows,low))
        order=tuple(low)+tuple(i for i in range(m) if i not in lowset)
        for n in range(r+1):
            CASES['two_tier_cardinality_targets']+=1
            chosen=greedy(rows,order,n)
            required_low=min(n,rlow)
            require(len(chosen)==n,'two_tier_cardinality')
            require(rank_minors(selected(rows,chosen))==n,'two_tier_independence_oracle')
            require(sum(i in lowset for i in chosen)==required_low,'two_tier_low_rank_saturation')
            candidates=independent_oracle(rows,n)
            best_low=max(sum(i in lowset for i in s) for s in candidates)
            require(best_low==required_low,'two_tier_saturation_is_best_possible')
            if n==r:
                require(rank_minors(selected(rows,chosen))==rank_minors(rows),'two_tier_full_span_rank')
            for tau,H in [(0,3),(2,5),(3,3),(-3,2),(-2,-1),(5,1)]:
                CASES['two_tier_cost_bounds']+=1
                costs=tuple((min(tau,H) if i in lowset else H)-(i%2) for i in range(m))
                require(all(costs[i]<=tau for i in low),'two_tier_low_cost_hypothesis')
                require(all(c<=H for c in costs),'two_tier_global_cost_hypothesis')
                cap=required_low*tau+(n-required_low)*H
                require(sum(costs[i] for i in chosen)<=cap,'two_tier_constructed_cost_upper')
                require(min(sum(costs[i] for i in s) for s in candidates)<=cap,'two_tier_exhaustive_feasibility')
                # With literal two-valued costs and tau<=H, the bound is sharp.
                if tau<=H:
                    literal=tuple(tau if i in lowset else H for i in range(m))
                    require(min(sum(literal[i] for i in s) for s in candidates)==cap,'two_tier_sharp_literal_cost')

def make_pools():
    pools=set()
    base2=((0,0),(1,0),(0,1),(1,1),(1,-1),(2,0))
    for ids in subsets(len(base2)):
        if len(ids)<=5:
            pools.add(selected(base2,ids))
    base3=((0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1))
    for ids in subsets(len(base3)):
        if len(ids)<=4:
            pools.add(selected(base3,ids))
    # Further full-rank and repeated-vector tagged-pool boundaries.
    pools.add(((1,0,0),(0,1,0),(0,0,1),(1,1,1),(2,2,2),(0,0,0)))
    pools.add(((1,0),(1,0),(2,0),(0,1),(0,0)))
    pools.add(((0,0),))
    return sorted(pools,key=lambda rows:(len(rows),rows))

def crossed_prime_control():
    rows=((1,0),(0,1))
    for depth in (1,2,5,11):
        CASES['crossed_prime_counterexamples']+=1
        e2=(0,depth)
        e3=(depth,0)
        local2=min(e2)
        local3=min(e3)
        total=tuple(2**e2[i]*3**e3[i] for i in range(2))
        require(local2==local3==0,'independent_prime_local_minima_zero')
        require(not any(e2[i]==local2 and e3[i]==local3 for i in range(2)),'no_single_row_attains_both_prime_minima')
        require(min(total)==2**depth>1,'common_family_positive_cost')
        require(min(total)>2**local2*3**local3,'sum_of_local_minima_not_feasible')
    return {'rows':rows,'prime_2_depths':[0,5],'prime_3_depths':[5,0],
            'independent_local_minimum_product':1,'common_one_row_minimum_product':32,
            'scope':'GENERIC_FINITE_COUNTEREXAMPLE_NOT_ACTUAL_P_ADIC_ROWS'}

def main():
    pools=make_pools()
    for rows in pools:
        CASES['row_pools']+=1
        for ids in subsets(len(rows)):
            s=selected(rows,ids)
            require(rank_gauss(s)==rank_minors(s),'gaussian_rank_equals_independent_minor_oracle')
        weighted_controls(rows,False)
        weighted_controls(rows,True)
        two_tier_controls(rows)
    counterexample=crossed_prime_control()
    require(any(not r for r in pools),'empty_pool_included')
    require(any(rank_minors(r)==0 and len(r)>0 for r in pools),'zero_rank_nonempty_pool_included')
    require(any(0<rank_minors(r)<len(r) for r in pools),'rank_deficient_pool_included')
    require(any(len(set(r))<len(r) for r in pools),'duplicate_tagged_row_pool_included')
    report={'schema':'R3_S34PLUS_EXACT_FINITE_SELECTION_CONTROLS_V1',
        'status':'PASS_EXACT_FINITE_CONTROLS','python_optimized':bool(sys.flags.optimize),
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'checks':sum(CHECKS.values()),'checks_by_property':dict(sorted(CHECKS.items())),
        'cases':dict(sorted(CASES.items())),'counterexample':counterexample,
        'rank_arithmetic':'EXACT_RATIONAL_GAUSSIAN_AND_SEPARATE_INTEGER_MINOR_ENUMERATION',
        'cost_arithmetic':'EXACT_INTEGER_SUMS_AND_PRODUCTS_WITH_RATIONAL_TAIL_IDENTITIES',
        'oracle':'EXHAUSTIVE_ALL_INDEPENDENT_CARDINALITY_N_SUBSETS',
        'boundary_coverage':['empty','zero rank','rank deficiency','zero target size','target above rank','tied weights','signed integer costs','tau greater than H','duplicate tagged rows'],
        'proof_acceptance':False,'actual_arithmetic_certificate':False,
        'independent_supplier_admitted':False,'general_theorem_proved_by_tests':False}
    print(json.dumps(report,indent=2,sort_keys=True))

if __name__=='__main__':
    main()

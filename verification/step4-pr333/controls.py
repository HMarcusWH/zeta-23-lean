"""Exact finite controls only; no arithmetic supplier or proof authority."""
from itertools import product, combinations_with_replacement
from math import comb
import json

def require(condition, message):
    if not condition:
        raise ValueError(message)

def abel(a, w):
    n = len(a)
    require(n == len(w) and n > 0, "domain")
    require(all(x >= 0 for x in w) and all(w[i] >= w[i+1] for i in range(n-1)), "weights")
    p = [sum(a[:k]) for k in range(1, n+1)]
    direct = sum(x*y for x,y in zip(a,w))
    rhs = p[-1]*w[-1] + sum(p[k]*(w[k]-w[k+1]) for k in range(n-1))
    bound = max(abs(x) for x in p)*w[0]
    require(direct == rhs and abs(direct) <= bound, "Abel identity/bound")

def main():
    count = 0
    for n in range(1,7):
        for a in product((-1,0,1), repeat=n):
            for ws in combinations_with_replacement(range(4),n):
                abel(a,ws[::-1])
                count += 1
    require(count == sum(3**n*comb(n+3,3) for n in range(1,7)) == 78321, "coverage")
    try:
        abel((1,-1),(0,1))
    except ValueError:
        pass
    else:
        raise ValueError("nonmonotone negative control accepted")
    scalar = 0
    for n,k,H,L,J,Q,g,delt,mr in product(range(3), repeat=9):
        d=n+k
        # The two expressions differ by precisely the same rearrangement.
        lhs=(2*d+n)*L+2*delt+J+k*(Q-H)-n*mr
        rhs=k*(mr+Q-H-L)+2*delt+J-d*(mr-3*L)
        require(lhs == rhs, "joint budget rearrangement")
        lhs2=(2*d+n)*L+2*delt+Q+k*g-k*H-n*mr
        rhs2=k*(mr-H-L)+Q+k*g+2*delt-d*(mr-3*L)
        require(lhs2==rhs2,"quotient budget rearrangement")
        scalar+=1
    print(json.dumps({"status":"FINITE_CONTROLS_PASS","abel_cases":count,
                      "scalar_cases":scalar,"negative_control":"rejected",
                      "proof_authority":False},sort_keys=True))

if __name__=="__main__":
    main()

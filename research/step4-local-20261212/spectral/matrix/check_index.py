"""Exact constants and optional Encabulator basis checks. Python 3.11+."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path
import sys


def require(condition):
    if not condition:
        raise ArithmeticError('failed guard')


def log_bounds(q):
    require(q>=1)
    t=(q-1)/(q+1)
    lower=2*sum(t**(2*k+1)/(2*k+1) for k in range(160))
    return lower,lower+2*t**321/(321*(1-t*t))


def constants():
    # Bound the maximum at the unique critical point of the logarithmic integral.
    u=Q(834,1000)
    require(log_bounds((1+u)/(1-u))[0] > 2/u)
    require(log_bounds(u*u/(1-u*u))[1] < Q(83,100))
    lo,hi=Q(14142,10000),Q(14143,10000)
    require(lo*lo<2<hi*hi)
    require(2*hi-2*log_bounds(1+lo)[0] < Q(107,100))
    c=Q(9,5)
    root=Q(14966,10000)
    require(root*root<c*c-1)
    require(2*log_bounds(c+root)[0]>Q(2385,1000))
    r=Q(391,2000)
    require(r*Q(2,3)*Q(999,1000)>Q(13,100))
    gap=(Q(1,4)-r*(Q(2,3)+c/6))*Q(2385,1000) - r*(Q(2,3)*Q(83,100)+Q(107,600))
    require(gap>Q(24,10000))
    print("PASS logarithmic integrals below .83 and 1.07, 2 acosh(1.8) above 2.385")
    print("PASS dimension coefficient",r*Q(2,3)*Q(999,1000),"and exponent margin",gap)


def basis(repo):
    analysis=repo.resolve()/'companions/discovery/analysis'
    require((analysis/'weil.py').is_file())
    sys.path.insert(0,str(analysis))
    import weil
    K=12
    seen=0
    for parity,odd in [('even',0),('odd',1)]:
        for r in range(4+odd,K+1):
            # Monic shifted basis up to a constant. The poles are at the integers.
            seed=[(-1)**j*comb(2*r,r+j)*j**odd if j<=r else 0 for j in range(K+1)]
            y={j:seed[abs(j)]*(-1 if j<0 and odd else 1) for j in range(-K,K+1)}
            for q in range(8):
                require(sum(a*j**q for j,a in y.items())==0)
            for k in range(2*K+2):
                z=Q(2*k+1,2)
                D=prod(z*z-i*i for i in range(1,K+1))
                num=prod(z*z-i*i for i in range(r+1,K+1))
                target=(-1)**r*factorial(2*r)*num*z**(odd-1)/D
                require(sum(a/(z-j) for j,a in y.items())==target)
                require(sum(a*(Q(7,3)+j*j)/(z-j) for j,a in y.items())==(Q(7,3)+z*z)*target)
            # Zero synthetic channels and shift -1 mean the form is just the metric.
            zeros=lambda n: [['0','0'] for _ in range(n)]
            goal={'kind':'weil-direction','parity':parity,'seed':list(map(str,seed)),
                  'aperture':'48','shift':'-1','archScalar':['0','0'],
                  'archDiagonal':zeros(K+1),'primeDiagonal':zeros(K+1),
                  'archModes':zeros(K),'primeModes':zeros(K)}
            answer=weil.verify(goal,weil.propose(goal))
            require(answer['sign']=='positive' and answer['status']=='conditional')
            require(answer['interval']==answer['physicalNormSquared'])
            seen+=1
    require(seen==17)
    print("PASS 9 even and 8 odd rational basis identities at K=12")
    print("PASS all 17 synthetic metric replays. No spectral sign inferred from these trials.")


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,help='Riemann-Encabulator-2 checkout')
    args=parser.parse_args()
    constants()
    if args.repo is not None:
        basis(args.repo)

"""Exact controls for Rebase and Synthesis. No large-scale inference."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product

def require(test):
    if not test: raise ArithmeticError("failed arithmetic control")

# Image and fiber identities. These are small models of the tower, not Data.
for N0 in (16,48,18480):
    h=(N0 & -N0).bit_length()-1
    for s in range(h+1,h+11):
        M=N0*3**5
        Q=2**(s-h)
        gen=(1+M)%(2**s)
        require(pow(gen,Q,2**s)==1 and pow(gen,Q//2,2**s)!=1)
        fibers=defaultdict(int)
        for t in range(2**s):
            fibers[(-1-M*t)%(2**s)]+=1
        require(set(fibers)=={(-pow(gen,j,2**s))%(2**s) for j in range(Q)})
        require(set(fibers.values())=={2**h})
print("30 exact tower image and fiber controls")

# Sphere construction and all modular forbidden ratios with repeats.
cases=0
for L,n,B in [(3,4,4),(4,4,4),(6,3,7),(8,4,4),(10,3,6)]:
    base=L*B
    Q=1<<((base**n-1).bit_length())
    spheres=defaultdict(list)
    for v in product(range(B),repeat=n):
        spheres[sum(t*t for t in v)].append(sum(t*base**j for j,t in enumerate(v)))
    A=max(spheres.values(),key=len)
    require(len(A)*n*B**2>=B**n)
    for j in range(2,L+1):
        for i in range(1,j):
            for w in A:
                right={i*(z-w)%Q for z in A}
                for v in A:
                    require(j*(v-w)%Q not in right or w==v)
                    cases+=1
print(cases,"modular midpoint and weighted-ratio tests")

# Costs normalized by D fa ell. Use weaker rational allowances.
for tc in [F(2),F(203,100)]:
    require(2*tc*(F(139,100)+F(1,100))<6)
    require(241+F(204,100)+6<250)
    require(1300+F(1001,1000)*(4*10**9+250)<5*10**9)
    require(F(1001,1000)*(4*10**9+250)<10**10)
    # ell>=4096 and b>=10^6, so D/n <= (1-2/10^12)^-1
    ratio=F(10**12,10**12-2)
    require(1+ratio*(2+F(6,4096**3)+F(204,100*4096**4))<F(300001,100000))
print("Both rational cost bounds and fixed aggregate comparison passed")
